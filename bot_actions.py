"""
[코스피 · 코스닥 시총 상위 200 올인원 스마트 알림 봇 (bot_actions.py - v14.2.2)]
- 유니버스: 코스피 시총 상위 200 + 코스닥 시총 상위 200 (보통주 400종목 + 기존 감시종목 추적 유지)
- 주요 반영 (v14.2.2):
  1. 성과 집계 손절 기준 통일: 카드가 '당일 저가 이탈'인 신호(NEW_1, NEW_6T)만 장중 저가 판정(진입일 추가 저가 이탈 포함),
     나머지(#2·#3·#4T·#5·#7T)는 진입일 종가 포함 '종가 기준' 손절 판정 + 돌파선 손절폭(-1.5%, 최대 -7%) 현실화
  2. 마감 CSV 동기화 대상을 종가 진입 시그널(#2·#3)로 한정(#1·#5 카드 손절·목표가 보존), 종가 재검증 탈락 건은 CANCELLED_CLOSE 제외
  3. 장중 및 마감 브리핑 모두 이중 돌파(#2+#3) 손절·목표가 통일 + 손절가 계산 기준 문구 명확화
  4. #6T·#7T 트리거를 09:30 이후 + 현재가(c) 기준 돌파로 변경(장초반 RVOL 튐·윗꼬리 오발동 차단)
  5. 마감 브리핑 돌파선 이격 10% 초과 감점, 10건 미만 '⚠️표본부족' 표기
"""

import os
import re
import csv
import json
import math
import time
import threading
import traceback
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone, timedelta

import requests
from requests.adapters import HTTPAdapter
import pandas as pd
import FinanceDataReader as fdr

KST = timezone(timedelta(hours=9))
STATE_FILE = "alert_state.json"
CSV_FILE = "signal_history.csv"
VOL_CURVE_FILE = "volume_curve_history.csv"
CURRENT_VERSION = 16
VOL_CURVE_FORMAT = "2"

# 카드가 '당일 저가 이탈'인 신호만 장중 저가로 손절 판정 (그 외는 종가 기준 판정)
INTRADAY_STOP_SIGS = {"NEW_1", "NEW_6T"}
# 마감 종가 확정 후 진입이 확정되는 시그널 (마감 브리핑 때 종가로 entry_price 동기화)
CLOSE_ENTRY_SIGS = {"NEW_2", "NEW_3"}

CSV_HEADERS = [
    "date", "code", "name", "market", "sig_id", "sig_label",
    "entry_price", "stop_price", "target_price",
    "days_elapsed", "d1_ret", "d5_ret", "max_high", "min_low", "outcome"
]

VOL_CURVE_BUCKETS = [
    f"{h:02d}{m:02d}"
    for h in range(9, 16)
    for m in range(0, 60, 10)
    if 910 <= (h * 100 + m) <= 1530
]
VOL_CURVE_HEADERS = ["date", "fmt"] + VOL_CURVE_BUCKETS

DEFAULT_VOL_CURVE = [
    (0.000, 0.055),
    (0.038, 0.145),
    (0.077, 0.230),
    (0.154, 0.350),
    (0.308, 0.500),
    (0.538, 0.680),
    (0.769, 0.840),
    (0.923, 0.930),
    (1.000, 1.000),
]

OHLCV_COLS = ["Open", "High", "Low", "Close", "Volume"]

# 특수 장 운영일 수동 테이블 ("YYYY-MM-DD": (개장HHMM, 마감HHMM)) — 매년 KRX 공지 확인 후 갱신 필요
SPECIAL_SESSIONS = {
    "2026-11-19": (1000, 1630),
    "2027-01-04": (1000, 1530),
}

CONFIG = {
    "TOP_N": 200,
    "EXCLUDE_PREFERRED": True,
    "THRESHOLDS": [-5.0, -10.0, -15.0],
    "PIVOT_WINDOW_DAYS": 10,
    "LOW_TOUCH_BUFFER_PCT": 0.5,
    "MIN_DROP_FOR_PREV_LOW": -1.5,
    "MIN_AMOUNT_FOR_PREV_LOW_UK": 150,
    "VOL_SURGE_PCT": 300.0,
    "MIN_TRADE_AMOUNT_UK": 200,
    "MIN_ADV20_KRW": 10_000_000_000,
    "COOLDOWN_TRADING_DAYS": 5,
    "HIST_LOW_REFRESH_DAYS": 7,
    "MAX_INDIVIDUAL_BASIC_ALERTS": 4,
    "MIN_HIST_BARS": 140,                      # 120일선 20일 기울기(ma120_20)에 최소 139봉 필요
    "LITE_MIN_BARS_FOR_RVOL": 20,              # 신규상장 라이트 기준선에서 RVOL 계산 최소 봉수
    "PRICE_BASIS_MISMATCH_PCT": 3.0,           # FDR 전일종가 vs 네이버 전일종가 괴리 허용치(초과 시 수정주가 의심)
    "CANDLE_B_MIN_AMOUNT_KRW": 30_000_000_000, # 기준봉 최소 거래대금
    "BREAKOUT_MIN_AMOUNT_KRW": 10_000_000_000, # #2·#3 돌파 최소 거래대금
    "DEFIANT_MIN_AMOUNT_KRW": 15_000_000_000,  # #6 역행강세 최소 거래대금
    "SETUP_TRACK_DAYS": 5,                     # 후속 트리거 추적 거래일
    "BATCH_CATCHUP_MIN": 120,                  # 마감 후 배치 캐치업 허용(분)
    "MIN_QUOTE_COVERAGE": 0.85,                # 마감 확정 처리에 필요한 시세 커버리지
    "MIN_CURVE_COVERAGE": 0.90,                # 거래량 곡선 기록에 필요한 커버리지
    "VOL_CURVE_KEEP_DAYS": 20,
    "COOLDOWN_PRUNE_DAYS": 90,                 # 이보다 오래된 쿨다운 기록은 정리(달력일)
    "HTTP_WORKERS": 10,
}

MARKET_LABEL = {
    "KOSPI": f"🔵 코스피 시총 TOP {CONFIG['TOP_N']} (KOSPI)",
    "KOSDAQ": f"🟠 코스닥 시총 TOP {CONFIG['TOP_N']} (KOSDAQ)",
}

PC_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36",
    "Referer": "https://finance.naver.com/",
}
MOBILE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Mobile Safari/537.36",
    "Referer": "https://m.stock.naver.com/",
    "Accept": "application/json",
}
FCHART_URL = "https://fchart.stock.naver.com/sise.nhn?symbol={sym}&timeframe=day&count={cnt}&requestType=0"

_TLS = threading.local()


# ======================================================================
# 공통 유틸
# ======================================================================
def now_kst():
    return datetime.now(KST)


def _norm_code(val):
    s = str(val).strip().upper()
    return s.zfill(6) if s.isdigit() else s


def _safe_float(val, default=0.0):
    if val is None:
        return default
    if isinstance(val, (int, float)):
        f = float(val)
        return f if math.isfinite(f) else default
    s = str(val).replace(",", "").strip()
    if not s or s == "-":
        return default
    try:
        f = float(s)
    except ValueError:
        return default
    return f if math.isfinite(f) else default


def _fnum(x, default=0.0):
    try:
        f = float(x)
    except (TypeError, ValueError):
        return default
    return f if math.isfinite(f) else default


def _row_float(row, col):
    if col not in row:
        return 0.0
    return _fnum(row[col])


def hhmm_add(hhmm, minutes):
    t = (hhmm // 100) * 60 + (hhmm % 100) + minutes
    return (t // 60) * 100 + (t % 60)


def hhmm_to_min(hhmm):
    return (hhmm // 100) * 60 + (hhmm % 100)


def _code_bucket(code):
    try:
        return int(code, 36)
    except ValueError:
        return sum(ord(ch) for ch in code)


def _calc_breakout_stop(c, line_price):
    """돌파 시그널 손절가: 종가 기준 돌파선(-1.5%) 이탈 기준, 과도한 이격 시 최대 -7% 제한"""
    return max(line_price * 0.985, c * 0.93)


def _calc_breakout_target(c, stop_p, hh120, hh240):
    """돌파 시그널 목표가: 120일 고점이 가까우면 240일 고점 또는 +15%로 확장"""
    min_target = max(c * 1.08, c + max(0.0, c - stop_p) * 1.5)
    if hh120 >= min_target:
        return hh120
    if hh240 >= min_target:
        return hh240
    return max(hh240, c * 1.15)


def get_session_schedule(date_str):
    open_hhmm, close_hhmm = SPECIAL_SESSIONS.get(date_str, (900, 1530))
    open_h, open_m = divmod(open_hhmm, 100)
    close_h, close_m = divmod(close_hhmm, 100)
    total_min = float((close_h * 60 + close_m) - (open_h * 60 + open_m))
    return {
        "open_hhmm": open_hhmm,
        "close_hhmm": close_hhmm,
        "open_h": open_h,
        "open_m": open_m,
        "total_min": max(60.0, total_min),
        "start_check": hhmm_add(open_hhmm, 5),
        "after_30m": hhmm_add(open_hhmm, 30),
        "after_1h": hhmm_add(open_hhmm, 60),
        "closing_check": hhmm_add(close_hhmm, 5),
        "catchup_end": hhmm_add(close_hhmm, CONFIG["BATCH_CATCHUP_MIN"]),
        "is_regular": (open_hhmm == 900 and close_hhmm == 1530),
    }


# ======================================================================
# 상태 파일 (로드 · 마이그레이션 · 검증 · 원자적 저장)
# ======================================================================
KEEP_ON_NEW_DAY = (
    "cooldowns", "hist_lows", "hist_low_dates", "hist_low_refs",
    "active_setups", "trading_dates", "weekly_sent_week", "level_src_override",
)
KEEP_ON_VERSION_CHANGE = KEEP_ON_NEW_DAY + (
    "alerted", "today_signals", "base_prices", "volume_curve_log",
)


def _default_state(today):
    return {
        "date": today,
        "version": CURRENT_VERSION,
        "universe": [],
        "base_prices": {},
        "base_price_fail": {},
        "short_hist": [],
        "level_retries": {},
        "level_src_override": {},
        "volume_curve_log": {},
        "alerted": {},
        "cooldowns": {},
        "hist_lows": {},
        "hist_low_dates": {},
        "hist_low_refs": {},
        "active_setups": {},
        "trading_dates": [],
        "today_signals": {},
        "levels": {},
        "index_base": {},
        "health": {},
        "weekly_sent_week": "",
    }


def _sanitize_state(state):
    defaults = _default_state(state.get("date", ""))
    for k, v in defaults.items():
        if k not in state or not isinstance(state[k], type(v)):
            state[k] = v

    clean_setups = {}
    for _, st in state["active_setups"].items():
        if not isinstance(st, dict):
            continue
        try:
            item = {
                "code": _norm_code(st["code"]),
                "name": str(st["name"]),
                "market": str(st["market"]),
                "sig_id": str(st["sig_id"]),
                "sig_label": str(st["sig_label"]),
                "created_date": str(st["created_date"])[:10],
                "setup_high": float(st["setup_high"]),
                "setup_low": float(st["setup_low"]),
                "setup_hh120": float(st.get("setup_hh120", 0.0) or 0.0),
                "stop_price": float(st["stop_price"]),
                "target_price": float(st["target_price"]),
            }
        except (KeyError, TypeError, ValueError) as e:
            print(f"손상된 active_setup 제거: {st} ({e})")
            continue
        clean_setups[f"{item['code']}:{item['sig_id']}"] = item
    state["active_setups"] = clean_setups

    vlog = {}
    for k, rec in state["volume_curve_log"].items():
        if isinstance(rec, dict) and str(k).isdigit() and _fnum(rec.get("v")) > 0 and _fnum(rec.get("b")) > 0:
            vlog[str(k)] = {"v": _fnum(rec["v"]), "b": _fnum(rec["b"]), "n": int(_fnum(rec.get("n")))}
    state["volume_curve_log"] = vlog

    try:
        base_dt = datetime.strptime(state["date"], "%Y-%m-%d")
        cutoff = (base_dt - timedelta(days=CONFIG["COOLDOWN_PRUNE_DAYS"])).strftime("%Y-%m-%d")
        state["cooldowns"] = {k: d for k, d in state["cooldowns"].items() if isinstance(d, str) and d >= cutoff}
        ov_cutoff = (base_dt - timedelta(days=20)).strftime("%Y-%m-%d")
        state["level_src_override"] = {
            k: d for k, d in state["level_src_override"].items() if isinstance(d, str) and len(d) == 10 and d >= ov_cutoff
        }
    except Exception:
        pass
    return state


def load_state(today):
    state = _default_state(today)
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                raise ValueError("상태 파일 최상위 구조가 dict가 아닙니다.")
            if data.get("date") == today and data.get("version") == CURRENT_VERSION:
                for k, v in state.items():
                    data.setdefault(k, v)
                state = data
            elif data.get("date") == today:
                print(f"버전 변경 감지(v{data.get('version')} → v{CURRENT_VERSION}): 발송 이력·쿨다운 보존, 기준선·유니버스 재계산")
                for k in KEEP_ON_VERSION_CHANGE:
                    if k in data:
                        state[k] = data[k]
            else:
                for k in KEEP_ON_NEW_DAY:
                    if k in data:
                        state[k] = data[k]
        except Exception as e:
            print(f"상태 파일 초기화(손상 복구): {e}")
    state["date"] = today
    state["version"] = CURRENT_VERSION
    return _sanitize_state(state)


def save_state(state):
    tmp = STATE_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=1)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, STATE_FILE)


def _checkpoint(state):
    """디스코드 발송 직후 호출: 이후 크래시·강제종료가 나도 중복 발송을 막는다."""
    try:
        save_state(state)
    except Exception as e:
        print(f"상태 체크포인트 저장 실패: {e}")


def can_fire_once(state, code, event_key):
    return event_key not in state["alerted"].get(code, [])


def commit_once(state, code, event_key):
    already = state["alerted"].setdefault(code, [])
    if event_key not in already:
        already.append(event_key)


def get_trading_day_diff(state, past_date, today_date):
    if past_date == today_date:
        return 0
    t_dates = state.get("trading_dates", [])
    if t_dates and t_dates[0] <= past_date and today_date in t_dates:
        return sum(1 for d in t_dates if past_date < d <= today_date)
    try:
        d1 = datetime.strptime(past_date, "%Y-%m-%d")
        d2 = datetime.strptime(today_date, "%Y-%m-%d")
        return max(0, int((d2 - d1).days * 5 / 7))
    except Exception:
        return 0


def can_fire_cooldown(state, code, sig_key):
    if not can_fire_once(state, code, sig_key):
        return False
    today = state["date"]
    last_date = state["cooldowns"].get(f"{code}:{sig_key}")
    if last_date and last_date != today:
        if get_trading_day_diff(state, last_date, today) < CONFIG["COOLDOWN_TRADING_DAYS"]:
            return False
    return True


def commit_cooldown(state, code, sig_key):
    commit_once(state, code, sig_key)
    state["cooldowns"][f"{code}:{sig_key}"] = state["date"]


def record_today_signal(state, code, name, market_type, sig_id, sig_label, entry_price, stop_price, target_price, buy_zone, log_csv=True):
    entry = state["today_signals"].setdefault(code, {
        "name": name,
        "market": market_type,
        "signals": {},
    })
    entry["signals"][sig_id] = {
        "label": sig_label,
        "entry": float(entry_price),
        "stop": float(stop_price),
        "target": float(target_price),
        "buy_zone": buy_zone,
    }
    if log_csv:
        append_signal_csv(
            date_str=state["date"],
            code=code,
            name=name,
            market=market_type,
            sig_id=sig_id,
            sig_label=sig_label,
            entry_price=entry_price,
            stop_price=stop_price,
            target_price=target_price,
        )


def register_active_setup(state, code, name, market_type, sig_id, sig_label, setup_high, setup_low, setup_hh120, stop_price, target_price):
    setups = state.setdefault("active_setups", {})
    setups[f"{code}:{sig_id}"] = {
        "code": code,
        "name": name,
        "market": market_type,
        "sig_id": sig_id,
        "sig_label": sig_label,
        "created_date": state["date"],
        "setup_high": float(setup_high),
        "setup_low": float(setup_low),
        "setup_hh120": float(setup_hh120),
        "stop_price": float(stop_price),
        "target_price": float(target_price),
    }


# ======================================================================
# CSV (원자적 저장 · 성과 백필)
# ======================================================================
def _read_csv_rows(path):
    if not os.path.exists(path):
        return []
    with open(path, "r", newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def _write_csv_atomic(path, headers, rows):
    tmp = path + ".tmp"
    with open(tmp, "w", newline="", encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f, fieldnames=headers, extrasaction="ignore", restval="")
        writer.writeheader()
        writer.writerows(rows)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def ensure_csv_exists():
    if not os.path.exists(CSV_FILE):
        _write_csv_atomic(CSV_FILE, CSV_HEADERS, [])


def _csv_row_final(r, state):
    if r.get("outcome") == "CANCELLED_CLOSE":
        return True
    elapsed = int(_safe_float(r.get("days_elapsed")))
    if elapsed < 5:
        return False
    if str(r.get("d5_ret", "")).strip() != "":
        return True
    return get_trading_day_diff(state, r.get("date", ""), state["date"]) >= 10


def get_open_csv_codes(state):
    codes = set()
    try:
        for r in _read_csv_rows(CSV_FILE):
            if r.get("code") and not _csv_row_final(r, state):
                codes.add(_norm_code(r["code"]))
    except Exception as e:
        print(f"CSV 추적 종목 조회 실패: {e}")
    return codes


def append_signal_csv(date_str, code, name, market, sig_id, sig_label, entry_price, stop_price, target_price):
    try:
        ensure_csv_exists()
        rows = _read_csv_rows(CSV_FILE)
        code = _norm_code(code)
        for r in rows:
            if r.get("date") == date_str and _norm_code(r.get("code", "")) == code and r.get("sig_id") == sig_id:
                return
        rows.append({
            "date": date_str,
            "code": code,
            "name": name,
            "market": market,
            "sig_id": sig_id,
            "sig_label": sig_label,
            "entry_price": round(float(entry_price), 2),
            "stop_price": round(float(stop_price), 2),
            "target_price": round(float(target_price), 2),
            "days_elapsed": 0,
            "d1_ret": "",
            "d5_ret": "",
            "max_high": round(float(entry_price), 2),
            "min_low": round(float(entry_price), 2),
            "outcome": "OPEN",
        })
        _write_csv_atomic(CSV_FILE, CSV_HEADERS, rows)
    except Exception as e:
        print(f"signal_history.csv 기록 실패({code}/{sig_id}): {e}")


def sync_closing_csv_targets(date_str, validated_map, live_snapshots):
    """장 마감 재검증 결과를 CSV에 반영: 종가 진입 신호(#2·#3)만 종가/손절/목표 동기화, 탈락 시 CANCELLED_CLOSE 처리."""
    if not os.path.exists(CSV_FILE):
        return
    try:
        rows = _read_csv_rows(CSV_FILE)
        changed = False
        for r in rows:
            if r.get("date") != date_str or r.get("outcome") == "CANCELLED_CLOSE":
                continue
            sig_id = r.get("sig_id")
            if sig_id not in CLOSE_ENTRY_SIGS:   # #1·#5 등은 카드에 적힌 값 유지
                continue
            code = _norm_code(r.get("code", ""))
            snap = live_snapshots.get(code)
            if code in validated_map and sig_id in validated_map[code]:
                meta = validated_map[code][sig_id]
                r["stop_price"] = round(float(meta["stop"]), 2)
                r["target_price"] = round(float(meta["target"]), 2)
                if snap:
                    ep = round(float(snap["c"]), 2)
                    r["entry_price"] = ep
                    r["max_high"] = ep
                    r["min_low"] = ep
                changed = True
            elif snap:
                r["outcome"] = "CANCELLED_CLOSE"
                changed = True
        if changed:
            _write_csv_atomic(CSV_FILE, CSV_HEADERS, rows)
    except Exception as e:
        print(f"CSV 마감 동기화 실패: {e}")


def update_signal_csv_performance(state, live_snapshots):
    """마감 확정 시 1회: 카드 손절 기준(장중 저가 vs 종가 기준)에 맞춰 D+1~D+5 성과를 재계산."""
    try:
        rows = _read_csv_rows(CSV_FILE)
    except Exception as e:
        print(f"성과 CSV 읽기 실패 → 이번 실행 스킵: {e}")
        return False
    if not rows:
        return True

    today = state["date"]
    t_dates = state.get("trading_dates", [])
    prev_td = t_dates[-2] if len(t_dates) >= 2 else ""
    pending = [r for r in rows if r.get("date", "") < today and r.get("code") and not _csv_row_final(r, state)]
    if not pending:
        return True

    starts = {}
    for r in pending:
        cd = _norm_code(r["code"])
        starts[cd] = min(starts.get(cd, r["date"]), r["date"])

    def _job(item):
        cd, start = item
        try:
            need_hist = any(d < today for d in t_dates if d >= start)
            if not need_hist:
                return cd, {}
            df, _src = _fetch_daily_ohlcv(cd, start_date=start, today_str=today, require_last=prev_td)
            if df is None:
                return cd, None
            return cd, {
                d: (float(rr["Open"]), float(rr["High"]), float(rr["Low"]), float(rr["Close"]))
                for d, rr in df.iterrows()
            }
        except Exception:
            return cd, None

    bars_by_code = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        for cd, out in ex.map(_job, list(starts.items())):
            bars_by_code[cd] = out

    changed = False
    for r in pending:
        cd = _norm_code(r["code"])
        hist_bars = bars_by_code.get(cd)
        if hist_bars is None:
            continue
        sig_date = r["date"]
        seq = [d for d in t_dates if sig_date < d <= today][:5]
        if not seq:
            continue
        bars = dict(hist_bars)
        snap = live_snapshots.get(cd)
        if snap and today in seq:
            bars[today] = (snap["o"], snap["h"], snap["l"], snap["c"])

        entry_p = _safe_float(r.get("entry_price"))
        stop_p = _safe_float(r.get("stop_price"))
        target_p = _safe_float(r.get("target_price"))
        if entry_p <= 0:
            continue

        close_basis = r.get("sig_id", "") not in INTRADAY_STOP_SIGS
        max_h, min_l = entry_p, entry_p
        outcome = "OPEN"
        d1, d5 = "", ""

        # 진입일 손절 판정: 종가 기준은 종가 이탈(<=), 장중 저가 기준(#1·#6T)은 진입 후 저가 갱신(<) 시 판정
        b0 = bars.get(sig_date)
        if b0 and stop_p > 0:
            if close_basis and b0[3] <= stop_p:
                outcome = "STOP_HIT"
            elif not close_basis and b0[2] < stop_p:   # 같은 값은 진입 전 저가라서 제외
                outcome = "STOP_HIT"

        for k, d in enumerate(seq, 1):
            b = bars.get(d)
            if not b:
                continue
            bo, bh, bl, bc = b
            max_h = max(max_h, bh)
            min_l = min(min_l, bl)
            if outcome == "OPEN":
                hit_target = target_p > 0 and bh >= target_p
                if close_basis:
                    if hit_target:
                        outcome = "TARGET_HIT"
                    elif stop_p > 0 and bc <= stop_p:
                        outcome = "STOP_HIT"
                else:
                    hit_stop = stop_p > 0 and bl <= stop_p
                    if hit_stop and hit_target:
                        if bo <= stop_p:
                            outcome = "STOP_HIT"
                        elif bo >= target_p:
                            outcome = "TARGET_HIT"
                        else:
                            outcome = "BOTH_HIT"
                    elif hit_stop:
                        outcome = "STOP_HIT"
                    elif hit_target:
                        outcome = "TARGET_HIT"
            ret = round(((bc / entry_p) - 1.0) * 100.0, 2)
            if k == 1:
                d1 = ret
            if k == 5:
                d5 = ret

        elapsed = len(seq)
        if elapsed >= 5 and outcome == "OPEN":
            outcome = "EXPIRED_5D" if d5 != "" else ("NO_DATA" if get_trading_day_diff(state, sig_date, today) >= 10 else "OPEN")

        new_vals = {
            "days_elapsed": min(5, elapsed),
            "max_high": round(max_h, 2),
            "min_low": round(min_l, 2),
            "outcome": outcome,
            "d1_ret": d1,
            "d5_ret": d5,
        }
        for key, val in new_vals.items():
            if key in ("d1_ret", "d5_ret") and val == "" and str(r.get(key, "")).strip() != "":
                continue
            if str(r.get(key, "")) != str(val):
                r[key] = val
                changed = True

    if changed:
        try:
            _write_csv_atomic(CSV_FILE, CSV_HEADERS, rows)
        except Exception as e:
            print(f"성과 CSV 저장 실패: {e}")
            return False
    return True


def build_weekly_performance_summary(max_chars=1500):
    try:
        rows = _read_csv_rows(CSV_FILE)
    except Exception:
        return ""
    aged = [
        r for r in rows
        if int(_safe_float(r.get("days_elapsed"))) >= 1
        and r.get("outcome") != "CANCELLED_CLOSE"
    ]
    if not aged:
        return ""

    by_sig = {}
    for r in aged:
        label = r.get("sig_label", "?")
        grp = by_sig.setdefault(label, {"cnt": 0, "closed": 0, "d1": [], "d5": [], "target": 0, "stop": 0})
        grp["cnt"] += 1
        if str(r.get("d1_ret", "")).strip() != "":
            grp["d1"].append(_safe_float(r["d1_ret"]))
        if str(r.get("d5_ret", "")).strip() != "":
            grp["d5"].append(_safe_float(r["d5_ret"]))
        outcome = r.get("outcome", "OPEN")
        if outcome != "OPEN":
            grp["closed"] += 1
        if outcome in ("TARGET_HIT", "BOTH_HIT"):
            grp["target"] += 1
        if outcome in ("STOP_HIT", "BOTH_HIT"):
            grp["stop"] += 1

    lines = ["📊 **시그널 누적 성과 (전체 기간 · D+1 이상 표본)**"]
    for label, g in sorted(by_sig.items()):
        d1_avg = f"{sum(g['d1']) / len(g['d1']):+.2f}%" if g["d1"] else "-"
        d5_avg = f"{sum(g['d5']) / len(g['d5']):+.2f}%" if g["d5"] else "-"
        denom = g["closed"] if g["closed"] > 0 else g["cnt"]
        t_rate = (g["target"] / denom) * 100.0
        s_rate = (g["stop"] / denom) * 100.0
        low_sample = " ⚠️표본부족" if g["cnt"] < 10 else ""
        line = f"• `{label}` ({g['cnt']}건/종료{g['closed']}{low_sample}): D+1 `{d1_avg}` | D+5 `{d5_avg}` | 목표 `{t_rate:.0f}%` / 손절 `{s_rate:.0f}%`"
        if sum(len(x) + 1 for x in lines) + len(line) > max_chars:
            lines.append("• …(이하 생략)")
            break
        lines.append(line)
    return "\n".join(lines)


# ======================================================================
# 장중 누적 거래량 곡선 (관측 시각 보간 + 커버리지 정규화)
# ======================================================================
def _interp_curve(points, x):
    if not points:
        return 1.0
    if x <= points[0][0]:
        return points[0][1]
    for i in range(1, len(points)):
        x0, y0 = points[i - 1]
        x1, y1 = points[i]
        if x <= x1:
            if x1 == x0:
                return y1
            return y0 + (y1 - y0) * ((x - x0) / (x1 - x0))
    return points[-1][1]


def save_daily_volume_curve(date_str, curve_log, final_v, final_b):
    if final_v <= 0 or final_b <= 0 or not curve_log:
        return False
    final_norm = final_v / final_b
    pts = []
    for key, rec in curve_log.items():
        m = hhmm_to_min(int(key))
        if m < 540 or m >= 930 or rec["b"] <= 0:
            continue
        pts.append((m, (rec["v"] / rec["b"]) / final_norm))
    pts.sort()
    mono, last = [], 0.0
    for m, r in pts:
        last = min(1.0, max(last, r))
        mono.append((m, last))
    mono.append((930, 1.0))
    if len(mono) < 4:
        return False

    new_row = {"date": date_str, "fmt": VOL_CURVE_FORMAT}
    first_m = mono[0][0]
    for b in VOL_CURVE_BUCKETS:
        bm = hhmm_to_min(int(b))
        if bm < first_m:
            new_row[b] = ""
            continue
        new_row[b] = round(min(1.0, max(0.01, _interp_curve(mono, bm))), 4)

    try:
        rows = [r for r in _read_csv_rows(VOL_CURVE_FILE) if r.get("fmt") == VOL_CURVE_FORMAT and r.get("date") != date_str]
    except Exception:
        rows = []
    rows.append(new_row)
    rows = sorted(rows, key=lambda r: r.get("date", ""))[-CONFIG["VOL_CURVE_KEEP_DAYS"]:]
    _write_csv_atomic(VOL_CURVE_FILE, VOL_CURVE_HEADERS, rows)
    return True


def _load_empirical_volume_curve():
    try:
        rows = [r for r in _read_csv_rows(VOL_CURVE_FILE) if r.get("fmt") == VOL_CURVE_FORMAT]
    except Exception:
        return None
    if len(rows) < 3:
        return None
    pts = []
    last_y = 0.0
    for b in VOL_CURVE_BUCKETS[:-1]:
        vals = [_safe_float(r.get(b)) for r in rows if str(r.get(b, "")).strip() != ""]
        vals = [x for x in vals if x > 0]
        if len(vals) >= 3:
            prog = (hhmm_to_min(int(b)) - 540) / 390.0
            avg_r = min(0.99, max(last_y, sum(vals) / len(vals)))
            pts.append((prog, avg_r))
            last_y = avg_r
    if len(pts) < 4:
        return None
    start_y = min(0.05, pts[0][1] * 0.8)
    return [(0.0, start_y)] + pts + [(1.0, 1.0)]


def get_market_elapsed_ratio(sched, at_dt, empirical_curve=None):
    hhmm = at_dt.hour * 100 + at_dt.minute
    if hhmm >= sched["close_hhmm"]:
        return 1.0
    market_open = at_dt.replace(hour=sched["open_h"], minute=sched["open_m"], second=0, microsecond=0)
    elapsed_min = max(5.0, (at_dt - market_open).total_seconds() / 60.0)
    progress = min(1.0, elapsed_min / sched["total_min"])
    curve = empirical_curve if (empirical_curve and sched["total_min"] == 390.0) else DEFAULT_VOL_CURVE
    return max(0.02, _interp_curve(curve, progress))


# ======================================================================
# 디스코드
# ======================================================================
def _ulen(s):
    return len(s.encode("utf-16-le")) // 2


def _clip(s, limit):
    s = "" if s is None else str(s)
    if _ulen(s) <= limit:
        return s
    s = s[: max(0, limit - 1)]
    while s and _ulen(s) > limit - 1:
        s = s[:-1]
    return s + "…"


def _fit_embed(embed):
    embed["title"] = _clip(embed.get("title", ""), 256)
    embed["description"] = _clip(embed.get("description", ""), 4096)
    if embed.get("author"):
        embed["author"]["name"] = _clip(embed["author"].get("name", ""), 256)
    fields = []
    for f in (embed.get("fields") or [])[:25]:
        fields.append({
            "name": _clip(f.get("name") or "\u200b", 256) or "\u200b",
            "value": _clip(f.get("value") or "-", 1024) or "-",
            "inline": bool(f.get("inline", False)),
        })
    if fields:
        embed["fields"] = fields
    else:
        embed.pop("fields", None)

    def _total():
        t = _ulen(embed["title"]) + _ulen(embed["description"])
        if embed.get("author"):
            t += _ulen(embed["author"]["name"])
        for f in embed.get("fields", []):
            t += _ulen(f["name"]) + _ulen(f["value"])
        return t

    limit = 5800
    total = _total()
    if total > limit:
        desc = embed["description"]
        embed["description"] = _clip(desc, max(300, _ulen(desc) - (total - limit)))
        while _total() > limit and embed.get("fields"):
            embed["fields"].pop()
            if not embed["fields"]:
                embed.pop("fields")
    return embed


def send_discord_embed(webhook_url, title, description, color, fields=None, author_text=None, mention=False):
    embed = {
        "title": title,
        "description": description,
        "color": int(color),
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }
    if author_text:
        embed["author"] = {"name": author_text}
    if fields:
        embed["fields"] = list(fields)
    embed = _fit_embed(embed)

    payload = {"embeds": [embed], "allowed_mentions": {"parse": []}}
    if mention:
        payload["content"] = "@everyone 🚨 **[핵심 퀀트 시그널]**"
        payload["allowed_mentions"] = {"parse": ["everyone"]}

    if os.getenv("DRY_RUN") == "1":
        print(f"[DRY_RUN] {embed['title']}")
        return True

    post_url = webhook_url + ("&" if "?" in webhook_url else "?") + "wait=true"
    for attempt in range(6):
        try:
            res = requests.post(post_url, json=payload, timeout=15)
        except requests.RequestException as e:
            print(f"디스코드 전송 네트워크 오류({attempt + 1}/6): {e}")
            time.sleep(2.0 * (attempt + 1))
            continue
        if res.status_code == 429:
            retry_after = 2.5
            try:
                retry_after = float(res.json().get("retry_after", retry_after))
            except Exception:
                ra = res.headers.get("Retry-After") or res.headers.get("X-RateLimit-Reset-After")
                retry_after = _safe_float(ra, 2.5)
            time.sleep(min(30.0, retry_after + 0.5))
            continue
        if res.status_code >= 500:
            time.sleep(2.0 * (attempt + 1))
            continue
        if 400 <= res.status_code < 500:
            print(f"디스코드 4xx 오류({res.status_code}) — 페이로드/웹훅 확인 필요: {res.text[:300]}")
            return False
        remaining = res.headers.get("X-RateLimit-Remaining")
        reset_after = _safe_float(res.headers.get("X-RateLimit-Reset-After"), 0.0)
        if remaining == "0" and reset_after > 0:
            time.sleep(min(10.0, reset_after + 0.2))
        else:
            time.sleep(1.1)
        return True
    return False


def send_individual_card(webhook_url, market_type, title, meaning, action_guide, color, fields, mention=False):
    full_fields = list(fields) + [{
        "name": "🧭 지금 해야 할 행동 / 체크포인트",
        "value": action_guide,
        "inline": False,
    }]
    return send_discord_embed(
        webhook_url,
        title=title,
        description=f"📖 **알림 의미:** {meaning}",
        color=color,
        fields=full_fields,
        author_text=MARKET_LABEL.get(market_type, market_type),
        mention=mention,
    )


# ======================================================================
# HTTP (스레드별 세션 · 재시도/백오프 · 2차 재수집)
# ======================================================================
def _session(kind):
    attr = f"s_{kind}"
    s = getattr(_TLS, attr, None)
    if s is None:
        s = requests.Session()
        s.headers.update(PC_HEADERS if kind == "pc" else MOBILE_HEADERS)
        adapter = HTTPAdapter(pool_connections=4, pool_maxsize=4)
        s.mount("https://", adapter)
        setattr(_TLS, attr, s)
    return s


def _http_get(url, kind="pc", timeout=8, retries=3):
    for attempt in range(retries):
        try:
            res = _session(kind).get(url, timeout=timeout)
        except requests.RequestException:
            time.sleep(0.5 * (2 ** attempt))
            continue
        if res.status_code in (403, 429) or res.status_code >= 500:
            wait = 0.8 * (2 ** attempt)
            ra = _safe_float(res.headers.get("Retry-After"), 0.0)
            time.sleep(min(10.0, max(wait, ra)))
            continue
        return res
    return None


def _parallel_fetch(fn, items, workers):
    results, retry = {}, []
    if not items:
        return results, []

    def _safe(item):
        try:
            return fn(item)
        except Exception:
            return item, None, True

    with ThreadPoolExecutor(max_workers=workers) as ex:
        for key, val, retryable in ex.map(_safe, items):
            if val is not None:
                results[key] = val
            elif retryable:
                retry.append(key)
    if retry:
        time.sleep(1.5)
        with ThreadPoolExecutor(max_workers=min(4, workers)) as ex:
            for key, val, _ in ex.map(_safe, retry):
                if val is not None:
                    results[key] = val
    failed = [k for k in retry if k not in results]
    return results, failed


def _parse_fchart_items(text):
    out = []
    for item in re.findall(r'data="([^"]+)"', text):
        p = item.split("|")
        if len(p) < 5:
            continue
        d = p[0].strip()
        if len(d) != 8 or not d.isdigit():
            continue
        out.append((
            f"{d[:4]}-{d[4:6]}-{d[6:8]}",
            _safe_float(p[1]), _safe_float(p[2]), _safe_float(p[3]), _safe_float(p[4]),
            _safe_float(p[5]) if len(p) > 5 else 0.0,
        ))
    out.sort(key=lambda x: x[0])
    return out


def _fetch_fchart_bars(symbol, count, timeout=8, retries=3):
    res = _http_get(FCHART_URL.format(sym=symbol, cnt=int(count)), kind="pc", timeout=timeout, retries=retries)
    if res is None:
        return None
    if res.status_code != 200:
        return []
    return _parse_fchart_items(res.text)


def fetch_naver_intraday_quotes(codes, today_str):
    code_list = list(dict.fromkeys(_norm_code(c) for c in codes if c))

    def _one(cd):
        bars = _fetch_fchart_bars(cd, 2)
        if bars is None:
            return cd, None, True
        if not bars or bars[-1][0] != today_str:
            return cd, None, False
        _, o, h, l, c, v = bars[-1]
        if c <= 0:
            return cd, None, False
        o = o if o > 0 else c
        h = max(h, c, o)
        l = min(l if l > 0 else c, c, o)
        prev_c = bars[-2][4] if len(bars) >= 2 else 0.0
        cr = ((c - prev_c) / prev_c) * 100.0 if prev_c > 0 else 0.0
        return cd, {
            "Close": c, "Open": o, "High": h, "Low": l, "Volume": v,
            "Amount": ((h + l + c) / 3.0) * v,
            "ChagesRatio": cr, "NaverPrevClose": prev_c,
        }, False

    quotes, failed = _parallel_fetch(_one, code_list, CONFIG["HTTP_WORKERS"])
    if failed:
        print(f"경고: 실시간 시세 수집 최종 실패 {len(failed)}종목 (예: {failed[:5]})")
    return quotes


def fetch_naver_basic_base_prices(codes):
    code_list = list(dict.fromkeys(_norm_code(c) for c in codes if c))

    def _one(cd):
        res = _http_get(f"https://m.stock.naver.com/api/stock/{cd}/basic", kind="mobile", timeout=8)
        if res is None:
            return cd, None, True
        if res.status_code != 200:
            return cd, None, False
        try:
            data = res.json()
        except ValueError:
            return cd, None, True
        cp = _safe_float(data.get("closePrice"))
        diff = abs(_safe_float(data.get("compareToPreviousClosePrice")))
        ratio = _safe_float(data.get("fluctuationsRatio"))
        dir_code = str((data.get("compareToPreviousPrice") or {}).get("code", ""))
        if cp <= 0:
            return cd, None, False
        if dir_code in ("1", "2"):
            base_p = cp - diff
        elif dir_code in ("4", "5"):
            base_p = cp + diff
        elif dir_code == "3":
            base_p = cp
        elif ratio > 0:
            base_p = cp - diff
        elif ratio < 0:
            base_p = cp + diff
        else:
            base_p = cp
        over_p = _safe_float((data.get("overMarketPriceInfo") or {}).get("overPrice"))
        has_over_gap = over_p > 0 and abs(over_p - cp) > 0.01
        if base_p <= 0:
            return cd, None, False
        return cd, (round(base_p, 4), has_over_gap), False

    results, failed = _parallel_fetch(_one, code_list, CONFIG["HTTP_WORKERS"])
    out = {cd: val[0] for cd, val in results.items()}
    over_cnt = sum(1 for val in results.values() if val[1])
    if code_list:
        print(f"모바일 basic 기준가 확보: {len(out)}/{len(code_list)}종목 (애프터마켓 가격괴리 진단: {over_cnt}/{len(out)})")
    return out, set(code_list) - set(out)


# ======================================================================
# 일봉 데이터 (FDR 1순위 · fchart 폴백 · 정규화)
# ======================================================================
def _empty_ohlcv():
    return pd.DataFrame(columns=OHLCV_COLS, dtype=float)


def _normalize_ohlcv(raw):
    df = raw.copy()
    df.index = pd.Index([str(d)[:10] for d in df.index])
    df = df[~df.index.duplicated(keep="last")].copy()
    for col in OHLCV_COLS:
        if col not in df.columns:
            df[col] = 0.0
        df[col] = pd.to_numeric(df[col], errors="coerce")
    if "Amount" in df.columns:
        df["Amount"] = pd.to_numeric(df["Amount"], errors="coerce")
    df["Volume"] = df["Volume"].fillna(0.0)
    df = df.loc[df["Close"].notna() & (df["Close"] > 0)].copy()
    c = df["Close"]
    for col in ["Open", "High", "Low"]:
        s = df[col]
        df[col] = s.where(s > 0, c)
    return df.sort_index()


def _fdr_daily_df(code, start_date, today_str):
    try:
        raw = fdr.DataReader(code, start_date) if start_date else fdr.DataReader(code)
    except Exception:
        return None
    if raw is None or "Close" not in getattr(raw, "columns", []):
        return None
    if len(raw) == 0:
        return _empty_ohlcv()
    df = _normalize_ohlcv(raw)
    if today_str:
        df = df[df.index < today_str]
    return df


def _fchart_daily_df(code, start_date, today_str):
    if start_date:
        try:
            ref = datetime.strptime(today_str, "%Y-%m-%d") if today_str else now_kst().replace(tzinfo=None)
            days = (ref - datetime.strptime(start_date, "%Y-%m-%d")).days
        except Exception:
            days = 430
        count = max(60, int(days * 0.75) + 40)
    else:
        count = 3000
    bars = _fetch_fchart_bars(code, count, timeout=15)
    if bars is None:
        return None
    if not bars:
        return _empty_ohlcv()
    raw = pd.DataFrame(bars, columns=["Date"] + OHLCV_COLS).set_index("Date")
    df = _normalize_ohlcv(raw)
    if start_date:
        df = df[df.index >= start_date]
    if today_str:
        df = df[df.index < today_str]
    return df


def _fetch_daily_ohlcv(code, start_date=None, today_str=None, require_last=None, prefer_fchart=False):
    order = [("FCHART", _fchart_daily_df), ("FDR", _fdr_daily_df)] if prefer_fchart else [("FDR", _fdr_daily_df), ("FCHART", _fchart_daily_df)]
    best, best_src, got_any = None, "FAIL", False
    for src, fn in order:
        df = fn(code, start_date, today_str)
        if df is None:
            continue
        got_any = True
        if len(df) == 0:
            continue
        if not require_last or df.index[-1] >= require_last:
            return df, src
        if best is None or df.index[-1] > best.index[-1]:
            best, best_src = df, src
    if best is not None:
        return best, best_src
    if got_any:
        return _empty_ohlcv(), "EMPTY"
    return None, "FAIL"


# ======================================================================
# 휴장 판정 · 거래일 · 지수 히스토리
# ======================================================================
def check_trading_day_and_index_history(state, sched):
    today_str = state["date"]

    probe = None
    for attempt in range(3):
        probe = _fetch_fchart_bars("005930", 200, timeout=10)
        if probe:
            break
        time.sleep(2.0 * (attempt + 1))
    if not probe:
        print("시세 서버(fchart) 조회 실패 → 휴장 여부 판정 불가. 상태 변경 없이 종료하고 다음 실행에서 재시도합니다.")
        return False

    probe_dates = [b[0] for b in probe if b[0] <= today_str]
    if not probe_dates or probe_dates[-1] != today_str:
        print(f"오늘은 휴장일입니다 ({today_str} 삼성전자 당일 체결 없음). 알림 없이 종료합니다.")
        return False

    older = [d for d in state.get("trading_dates", []) if d < probe_dates[0]]
    state["trading_dates"] = sorted(set(older) | set(probe_dates))[-250:]
    prev_trading_day = state["trading_dates"][-2] if len(state["trading_dates"]) >= 2 else ""

    idx_base = state.get("index_base") or {}
    if idx_base.get("valid") and "KS11" in idx_base and "KQ11" in idx_base:
        return True

    start_date = (datetime.strptime(today_str, "%Y-%m-%d") - timedelta(days=430)).strftime("%Y-%m-%d")
    new_base = {"valid": True}
    for idx_code, sym in (("KS11", "KOSPI"), ("KQ11", "KOSDAQ")):
        entry = None
        bars = _fetch_fchart_bars(sym, 220, timeout=10)
        if bars:
            parsed = [(b[0], b[4]) for b in bars if b[0] < today_str and b[4] > 0]
            if len(parsed) >= 130 and (not prev_trading_day or parsed[-1][0] == prev_trading_day):
                recent = parsed[-160:]
                entry = {
                    "prev_close": float(recent[-1][1]),
                    "last_date": recent[-1][0],
                    "closes_map": {d: float(c) for d, c in recent},
                }
        if entry is None:
            try:
                df = _fdr_daily_df(idx_code, start_date, today_str)
                if df is not None and len(df) >= 130 and (not prev_trading_day or df.index[-1] == prev_trading_day):
                    tail = df["Close"].tail(160)
                    entry = {
                        "prev_close": float(tail.iloc[-1]),
                        "last_date": str(tail.index[-1]),
                        "closes_map": {str(d): float(v) for d, v in tail.items()},
                    }
            except Exception as e:
                print(f"지수({idx_code}) FDR 조회 오류: {e}")
        if entry is None:
            print(f"경고: {idx_code} 히스토리 수집 실패 또는 직전 거래일({prev_trading_day}) 불일치 → 지수 의존 시그널 보류")
            new_base["valid"] = False
        else:
            new_base[idx_code] = entry
    state["index_base"] = new_base
    return True


# ======================================================================
# 유니버스
# ======================================================================
def _get_etf_code_set():
    try:
        etf = fdr.StockListing("ETF/KR")
        sym_col = "Symbol" if "Symbol" in etf.columns else "Code"
        return {_norm_code(x) for x in etf[sym_col].dropna().tolist()}
    except Exception:
        return set()


def _is_excluded_name(nm):
    return "스팩" in nm or "ETN" in nm or "ETF" in nm or bool(re.search(r"\d+호$", nm))


def _fetch_naver_market_cap_fallback(market, tracked_codes, etf_codes):
    seen, rows = set(), []
    for page in range(1, 9):
        res = _http_get(f"https://m.stock.naver.com/api/stocks/marketValue/{market}?page={page}&pageSize=100", kind="mobile", timeout=10)
        stocks = []
        if res is not None and res.status_code == 200:
            try:
                stocks = res.json().get("stocks") or []
            except ValueError:
                stocks = []
        if not stocks:
            if page == 1:
                print(f"네이버 모바일 시총 API({market}) 응답 없음")
            break
        for st in stocks:
            cd = _norm_code(st.get("itemCode", ""))
            nm = str(st.get("stockName", "")).strip()
            if not cd or cd in seen:
                continue
            seen.add(cd)
            if cd in etf_codes or (CONFIG["EXCLUDE_PREFERRED"] and not cd.endswith("0")) or _is_excluded_name(nm):
                continue
            rows.append({"Code": cd, "Name": nm, "MarketType": market, "ListingClose": 0.0})
        if len(rows) >= CONFIG["TOP_N"] and (not tracked_codes or tracked_codes.issubset(seen) or page >= 5):
            break
        time.sleep(0.15)

    if len(rows) < CONFIG["TOP_N"]:
        sosok = "0" if market == "KOSPI" else "1"
        for page in range(1, 16):
            res = _http_get(f"https://finance.naver.com/sise/sise_market_sum.naver?sosok={sosok}&page={page}", kind="pc", timeout=10)
            if res is None or res.status_code != 200:
                break
            html = res.content.decode("cp949", errors="replace")
            matches = re.findall(r'href="/item/main\.naver\?code=([0-9A-Za-z]{6})"[^>]*>([^<]+)</a>', html)
            if not matches:
                break
            for raw_cd, nm in matches:
                cd = _norm_code(raw_cd)
                if cd in seen:
                    continue
                seen.add(cd)
                nm = nm.strip()
                if cd in etf_codes or (CONFIG["EXCLUDE_PREFERRED"] and not cd.endswith("0")) or _is_excluded_name(nm):
                    continue
                rows.append({"Code": cd, "Name": nm, "MarketType": market, "ListingClose": 0.0})
            if len(rows) >= CONFIG["TOP_N"]:
                break
            time.sleep(0.2)

    df = pd.DataFrame(rows)
    if df.empty:
        return df
    top_df = df.head(CONFIG["TOP_N"]).copy()
    top_df["InTop200"] = True
    extra_df = df[df["Code"].isin(tracked_codes) & ~df["Code"].isin(top_df["Code"])].copy()
    if not extra_df.empty:
        extra_df["InTop200"] = False
        return pd.concat([top_df, extra_df], ignore_index=True)
    return top_df


def build_universe(state):
    cached_universe = state.get("universe") or []
    if len(cached_universe) >= CONFIG["TOP_N"] * 2:
        combined = pd.DataFrame(cached_universe)
        print(f"당일 유니버스 캐시 사용 ({len(combined)}종목)")
    else:
        tracked_codes = {_norm_code(st["code"]) for st in state.get("active_setups", {}).values()} | get_open_csv_codes(state)
        etf_codes = _get_etf_code_set()
        frames = []
        for market in ["KOSPI", "KOSDAQ"]:
            try:
                df = fdr.StockListing(market).copy()
                if "Code" not in df.columns and "Symbol" in df.columns:
                    df["Code"] = df["Symbol"]
                df["Code"] = df["Code"].apply(_norm_code)
                df["MarketType"] = market
                if etf_codes:
                    df = df[~df["Code"].isin(etf_codes)]
                if CONFIG["EXCLUDE_PREFERRED"]:
                    df = df[df["Code"].str.endswith("0")]
                if "Name" in df.columns:
                    df = df[~df["Name"].astype(str).apply(_is_excluded_name)]
                if "Marcap" not in df.columns:
                    raise ValueError(f"KRX {market} 시가총액(Marcap) 컬럼 누락")
                df["Marcap"] = pd.to_numeric(df["Marcap"], errors="coerce")
                if df["Marcap"].notna().sum() < CONFIG["TOP_N"]:
                    raise ValueError(f"KRX {market} 시가총액(Marcap) 데이터 누락")
                df = df.sort_values("Marcap", ascending=False).reset_index(drop=True)
                df["ListingClose"] = pd.to_numeric(df["Close"], errors="coerce").fillna(0.0) if "Close" in df.columns else 0.0

                top_df = df.head(CONFIG["TOP_N"]).copy()
                if market == "KOSPI" and not {"005930", "000660"}.issubset(set(top_df["Code"])):
                    raise ValueError("KRX KOSPI 대형주(삼성전자·SK하이닉스) 누락 감지")
                if market == "KOSDAQ" and not {"247540", "086520", "196170"}.intersection(set(top_df["Code"])):
                    raise ValueError("KRX KOSDAQ 대형주(에코프로비엠·에코프로·알테오젠) 누락 감지")
                if len(top_df) < CONFIG["TOP_N"]:
                    raise ValueError(f"KRX {market} 종목 수 부족 ({len(top_df)}종목)")

                top_df["InTop200"] = True
                extra_df = df[df["Code"].isin(tracked_codes) & ~df["Code"].isin(top_df["Code"])].copy()
                if not extra_df.empty:
                    extra_df["InTop200"] = False
                    frames.append(pd.concat([top_df, extra_df], ignore_index=True))
                else:
                    frames.append(top_df)
            except Exception as e:
                print(f"KRX {market} 목록 조회 보완 -> 네이버 시총 순위 폴백 사용: {e}")
                fb_df = _fetch_naver_market_cap_fallback(market, tracked_codes, etf_codes)
                if len(fb_df) < CONFIG["TOP_N"]:
                    time.sleep(1.5)
                    retry_df = _fetch_naver_market_cap_fallback(market, tracked_codes, etf_codes)
                    if len(retry_df) > len(fb_df):
                        fb_df = retry_df
                print(f"네이버 폴백 {market} 확보: {len(fb_df)}종목")
                if not fb_df.empty:
                    frames.append(fb_df)

        if not frames:
            raise RuntimeError("코스피/코스닥 종목 목록 조회에 모두 실패했습니다.")

        combined = pd.concat(frames, ignore_index=True).drop_duplicates(subset=["Code"], keep="first").reset_index(drop=True)
        keep_cols = ["Code", "Name", "MarketType", "InTop200", "ListingClose"]
        for kc in keep_cols:
            if kc not in combined.columns:
                combined[kc] = 0.0 if kc == "ListingClose" else (True if kc == "InTop200" else "")
        combined = combined[keep_cols].copy()
        combined["InTop200"] = combined["InTop200"].fillna(False).astype(bool)
        if len(combined) >= CONFIG["TOP_N"] * 2:
            state["universe"] = combined.to_dict("records")

    combined["Code"] = combined["Code"].apply(_norm_code)
    if "ListingClose" not in combined.columns:
        combined["ListingClose"] = 0.0
    combined["ListingClose"] = pd.to_numeric(combined["ListingClose"], errors="coerce").fillna(0.0)
    if "InTop200" not in combined.columns:
        combined["InTop200"] = True

    bp_cache = state.setdefault("base_prices", {})
    bp_fail = state.setdefault("base_price_fail", {})
    missing_bp = [cd for cd in combined["Code"].tolist() if cd not in bp_cache and bp_fail.get(cd, 0) < 3]
    if missing_bp:
        fetched, failed = fetch_naver_basic_base_prices(missing_bp)
        bp_cache.update(fetched)
        for cd in failed:
            bp_fail[cd] = bp_fail.get(cd, 0) + 1
    return combined


def sync_live_quotes(state, universe_df):
    today = state["date"]
    combined = universe_df.copy()
    quotes = fetch_naver_intraday_quotes(combined["Code"].tolist(), today)
    quote_dt = now_kst()

    for col in ["Open", "High", "Low", "Close", "Volume", "Amount", "ChagesRatio", "NaverPrevClose"]:
        combined[col] = combined["Code"].map(lambda cd, _c=col: float(quotes.get(cd, {}).get(_c, 0.0)))

    top_mask = combined["InTop200"].astype(bool)
    top_total = int(top_mask.sum())
    top_quoted = int((top_mask & (combined["Close"] > 0)).sum())
    coverage = (top_quoted / top_total) if top_total else 0.0
    ss = quotes.get("005930")
    ss_txt = f" | 삼성전자 {ss['ChagesRatio']:+.2f}%" if ss else ""
    print(f"실시간 시세 동기화: {len(quotes)}/{len(combined)}종목 (TOP 커버리지 {coverage:.1%}){ss_txt}")

    idx_base = state.get("index_base", {})
    idx_live_map, idx_chg_map = {}, {}
    if idx_base.get("valid"):
        for idx_code, sym in (("KS11", "KOSPI"), ("KQ11", "KOSDAQ")):
            prev_idx = _fnum(idx_base.get(idx_code, {}).get("prev_close"))
            bars = _fetch_fchart_bars(sym, 2)
            if bars and bars[-1][0] == today and bars[-1][4] > 0 and prev_idx > 0:
                live_v = bars[-1][4]
                idx_live_map[idx_code] = live_v
                idx_chg_map[idx_code] = round(((live_v / prev_idx) - 1.0) * 100.0, 4)
        if len(idx_chg_map) < 2:
            etf_quotes = fetch_naver_intraday_quotes(["069500", "229200"], today)
            for idx_code, etf_cd in (("KS11", "069500"), ("KQ11", "229200")):
                prev_idx = _fnum(idx_base.get(idx_code, {}).get("prev_close"))
                if idx_code not in idx_chg_map and etf_cd in etf_quotes and prev_idx > 0:
                    pct = etf_quotes[etf_cd]["ChagesRatio"]
                    idx_chg_map[idx_code] = round(pct, 4)
                    idx_live_map[idx_code] = prev_idx * (1.0 + pct / 100.0)

    idx_valid = bool(idx_base.get("valid")) and "KS11" in idx_chg_map and "KQ11" in idx_chg_map
    print(f"실시간 지수 등락률(%): {idx_chg_map} (valid={idx_valid})")
    return combined, idx_valid, idx_live_map, idx_chg_map, quote_dt, coverage


# ======================================================================
# 일봉 기준선 계산
# ======================================================================
def _need_full_hist_refresh(code, today_str, last_refreshed_str, cached_hist_low, cached_ref):
    if cached_hist_low is None or _fnum(cached_hist_low) <= 0 or not last_refreshed_str or not cached_ref:
        return True
    try:
        d1 = datetime.strptime(last_refreshed_str, "%Y-%m-%d")
        d2 = datetime.strptime(today_str, "%Y-%m-%d")
        bdays = len(pd.bdate_range(d1, d2)) - 1
        n = max(1, int(CONFIG["HIST_LOW_REFRESH_DAYS"]))
        if bdays < n:
            return False
        if bdays < n * 2:
            today_ord = len(pd.bdate_range("2020-01-01", d2))
            return (_code_bucket(code) % n) == (today_ord % n)
        return True
    except Exception:
        return True


def _calc_lite_levels(hist, src):
    c = hist["Close"].astype(float)
    h = hist["High"].astype(float)
    l = hist["Low"].astype(float)
    v = hist["Volume"].astype(float)
    n = len(hist)
    amt = ((h + l + c) / 3.0) * v
    return {
        "lite": True,
        "src": src,
        "bars": n,
        "prev_close": _fnum(c.iloc[-1]),
        "prev_high": _fnum(h.iloc[-1]),
        "avg_vol_20": _fnum(v.tail(20).mean()) if n >= CONFIG["LITE_MIN_BARS_FOR_RVOL"] else 0.0,
        "adv20": _fnum(amt.tail(20).mean()),
        "hist_low": 0.0,
        "prev_low": 0.0,
        "hh19": _fnum(h.tail(19).max()),
        "c_5_ago": _fnum(c.iloc[-5]) if n >= 5 else 0.0,
    }


def _calc_single_stock_levels(code, market_type, idx_closes_map, cached_hist_low, cached_ref, need_full_refresh, prev_trading_day, today_str, prefer_fchart):
    try:
        start_430 = (datetime.strptime(today_str, "%Y-%m-%d") - timedelta(days=430)).strftime("%Y-%m-%d")
        hist, src = _fetch_daily_ohlcv(
            code, start_date=None if need_full_refresh else start_430,
            today_str=today_str, require_last=prev_trading_day, prefer_fchart=prefer_fchart,
        )
        if hist is None:
            return code, None, None, "FAIL", "일봉 조회 실패"
        if len(hist) == 0:
            return code, None, None, "NEW_TODAY", ""

        corp_action = False
        if not need_full_refresh and cached_ref:
            ref_d, ref_c = str(cached_ref[0]), _fnum(cached_ref[1])
            if ref_d in hist.index and ref_c > 0:
                cur_c = _fnum(hist.at[ref_d, "Close"])
                if cur_c > 0 and abs(cur_c / ref_c - 1.0) > 0.005:
                    full_hist, full_src = _fetch_daily_ohlcv(code, None, today_str, prev_trading_day, prefer_fchart)
                    if full_hist is None or len(full_hist) == 0:
                        return code, None, None, "FAIL", "수정주가 감지 후 전체 재조회 실패"
                    hist, src, need_full_refresh, corp_action = full_hist, full_src, True, True

        if prev_trading_day and hist.index[-1] != prev_trading_day:
            return code, None, None, "STALE", f"최종일 {hist.index[-1]}"

        valid_lows = hist["Low"][hist["Low"] > 0]
        window_low = _fnum(valid_lows.min()) if len(valid_lows) > 0 else 0.0
        if need_full_refresh or not cached_hist_low:
            hist_low = window_low
        else:
            hist_low = min(_fnum(cached_hist_low), window_low) if window_low > 0 else _fnum(cached_hist_low)
        hl_info = {
            "low": hist_low,
            "ref": [str(hist.index[-1]), _fnum(hist["Close"].iloc[-1])],
            "full": need_full_refresh,
            "corp_action": corp_action,
        }

        if len(hist) < CONFIG["MIN_HIST_BARS"]:
            return code, hl_info, _calc_lite_levels(hist, src), "LITE", ""

        hist = hist.tail(320)
        o = hist["Open"].astype(float)
        h = hist["High"].astype(float)
        l = hist["Low"].astype(float)
        c = hist["Close"].astype(float)
        v = hist["Volume"].astype(float)
        typical_amt = ((h + l + c) / 3.0) * v
        if "Amount" in hist.columns and hist["Amount"].notna().sum() >= 20:
            amt = hist["Amount"].astype(float).where(hist["Amount"] > 0, typical_amt).fillna(typical_amt)
        else:
            amt = typical_amt

        prev_close = float(c.iloc[-1])
        prev_high = float(h.iloc[-1])
        prev_vol = float(v.iloc[-1])
        avg_vol_20 = float(v.tail(20).mean())
        adv20 = float(amt.tail(20).mean())

        w = CONFIG["PIVOT_WINDOW_DAYS"]
        recent_150 = l.tail(150).iloc[:-3].values
        pivots_10 = []
        for i in range(w, len(recent_150) - w):
            win = recent_150[i - w: i + w + 1]
            if recent_150[i] > 0 and recent_150[i] == win.min():
                pivots_10.append(float(recent_150[i]))
        below_10 = [p for p in pivots_10 if p < prev_close * 0.99]
        prev_low = max(below_10) if below_10 else 0.0

        l_120 = l.tail(120).values
        h_120 = h.tail(120).values
        sweep_pl_candidates = []
        for i in range(5, len(l_120) - 10):
            win = l_120[i - 5: i + 6]
            pl_val = float(l_120[i])
            if pl_val > 0 and pl_val == win.min():
                after_lows = l_120[i + 1:]
                after_highs = h_120[i + 1:]
                if after_lows.min() >= pl_val and after_highs.max() >= pl_val * 1.08 and pl_val < prev_close:
                    sweep_pl_candidates.append(pl_val)
        sweep_pl = max(sweep_pl_candidates) if sweep_pl_candidates else 0.0

        ma20_s = c.rolling(20).mean()
        ma60_s = c.rolling(60).mean()
        ma120_s = c.rolling(120).mean()

        r_s = pd.concat([ma60_s, ma120_s], axis=1).max(axis=1)
        below_120_cnt = int((c.tail(40) < ma120_s.tail(40)).sum())
        clear_r_20 = bool((c.tail(20) <= r_s.tail(20)).all())
        ma_base_ok = (below_120_cnt >= 32) and clear_r_20

        tenkan_s = (h.rolling(9).max() + l.rolling(9).min()) / 2.0
        kijun_s = (h.rolling(26).max() + l.rolling(26).min()) / 2.0
        span_a = (tenkan_s + kijun_s) / 2.0
        span_b = (h.rolling(52).max() + l.rolling(52).min()) / 2.0
        raw_top = pd.concat([span_a, span_b], axis=1).max(axis=1)
        cloud_top_s = raw_top.shift(25)
        ichimoku_top_today = _fnum(raw_top.iloc[-25]) if len(raw_top) >= 25 else 0.0
        cloud_tail = cloud_top_s.tail(20)
        ichimoku_clear_20 = bool((c.tail(20) <= cloud_tail).all()) if cloud_tail.notna().all() else False

        pct_chg_s = c.pct_change() * 100.0

        min_b_pct = 5.0 if market_type == "KOSPI" else 7.0
        candle_b = None
        for offset in range(2, 11):
            idx = len(c) - offset
            if idx < 21:
                continue
            b_o, b_c, b_h, b_l = float(o.iloc[idx]), float(c.iloc[idx]), float(h.iloc[idx]), float(l.iloc[idx])
            b_v, b_a = float(v.iloc[idx]), float(amt.iloc[idx])
            b_prev_c = float(c.iloc[idx - 1])
            b_avg_v20 = float(v.iloc[idx - 20: idx].mean())
            if b_prev_c <= 0 or b_avg_v20 <= 0:
                continue
            b_chg = ((b_c - b_prev_c) / b_prev_c) * 100.0
            b_clv = ((b_c - b_l) / (b_h - b_l)) if b_h > b_l else 0.5
            if (
                b_chg >= min_b_pct
                and b_v >= b_avg_v20 * 3.0
                and b_a >= CONFIG["CANDLE_B_MIN_AMOUNT_KRW"]
                and b_c > b_o
                and b_clv >= 0.6
            ):
                b_mid = (b_o + b_c) / 2.0
                subsequent_closes = c.iloc[idx + 1:]
                if len(subsequent_closes) > 0 and bool((subsequent_closes >= b_mid).all()):
                    candle_b = {"open": b_o, "close": b_c, "high": b_h, "mid": b_mid, "vol": b_v}
                    break

        rs_valid, max_rs_120, rs_20_ago, rs_new_10d = False, 0.0, 0.0, False
        if idx_closes_map:
            idx_s = pd.Series(idx_closes_map, dtype=float)
            aligned = idx_s.reindex(c.index)
            rs_s = (c / aligned).replace([float("inf"), float("-inf")], float("nan")).dropna()
            rs_vals = rs_s.tail(130).tolist()
            if len(rs_vals) >= 120:
                rs_valid = True
                max_rs_120 = max(rs_vals[-120:])
                rs_20_ago = rs_vals[-20]
                for k in range(1, 11):
                    if len(rs_vals) < k + 120:
                        break
                    if rs_vals[-k] > max(rs_vals[-k - 120: -k]):
                        rs_new_10d = True
                        break

        info = {
            "lite": False,
            "src": src,
            "bars": len(hist),
            "prev_close": prev_close,
            "prev_high": prev_high,
            "avg_vol_20": _fnum(avg_vol_20),
            "adv20": _fnum(adv20),
            "prev_low": prev_low,
            "hist_low": hist_low,
            "sweep_pl": sweep_pl,
            "prev_vol": prev_vol,
            "sum_c_4": _fnum(c.tail(4).sum()),
            "sum_c_19": _fnum(c.tail(19).sum()),
            "sum_c_59": _fnum(c.tail(59).sum()),
            "sum_c_119": _fnum(c.tail(119).sum()),
            "ma20_5": _fnum(ma20_s.iloc[-5]),
            "ma60_10": _fnum(ma60_s.iloc[-10]),
            "ma120_20": _fnum(ma120_s.iloc[-20]),
            "c_5_ago": _fnum(c.iloc[-5]),
            "c_25_ago": _fnum(c.iloc[-25]),
            "ma_base_ok": bool(ma_base_ok),
            "ichimoku_top": ichimoku_top_today,
            "ichimoku_clear_20": ichimoku_clear_20,
            "hh8": _fnum(h.tail(8).max()),
            "ll8": _fnum(l.tail(8).min()),
            "hh25": _fnum(h.tail(25).max()),
            "ll25": _fnum(l.tail(25).min()),
            "hh19": _fnum(h.tail(19).max()),
            "hh60": _fnum(h.tail(60).max()),
            "hh120": _fnum(h.tail(120).max()),
            "hh240": _fnum(h.tail(240).max()),
            "vol_3d_avg": _fnum(v.tail(3).mean()),
            "min_chg_4d": _fnum(pct_chg_s.tail(4).min()),
            "ma20_touch_10d": bool((l.tail(10) <= ma20_s.tail(10) * 1.01).any()),
            "candle_b": candle_b,
            "rs_valid": rs_valid,
            "max_rs_120": _fnum(max_rs_120),
            "rs_new_10d": rs_new_10d,
            "rs_20_ago": _fnum(rs_20_ago),
        }
        return code, hl_info, info, "OK", ""
    except Exception as e:
        return code, None, None, "FAIL", f"{type(e).__name__}: {e}"


def ensure_daily_levels(state, df):
    idx_base = state.get("index_base", {})
    idx_hist_ok = bool(idx_base.get("valid"))
    ks_map = idx_base.get("KS11", {}).get("closes_map", {}) if idx_hist_ok else {}
    kq_map = idx_base.get("KQ11", {}).get("closes_map", {}) if idx_hist_ok else {}
    hist_lows = state.setdefault("hist_lows", {})
    hist_low_dates = state.setdefault("hist_low_dates", {})
    hist_low_refs = state.setdefault("hist_low_refs", {})
    short_hist_set = set(state.setdefault("short_hist", []))
    retries = state.setdefault("level_retries", {})
    src_override = state.setdefault("level_src_override", {})
    today_str = state["date"]
    t_dates = state.get("trading_dates", [])
    prev_trading_day = t_dates[-2] if len(t_dates) >= 2 else ""

    missing = []
    for _, row in df.iterrows():
        code = _norm_code(row["Code"])
        if code in short_hist_set or retries.get(code, 0) >= 2:
            continue
        existing = state["levels"].get(code)
        need_rs_rebuild = (
            existing is not None
            and not existing.get("lite")
            and idx_hist_ok
            and not existing.get("rs_valid", False)
            and retries.get(f"{code}:RS", 0) < 1
        )
        if existing is None or need_rs_rebuild:
            if need_rs_rebuild:
                retries[f"{code}:RS"] = 1
            need_full = _need_full_hist_refresh(code, today_str, hist_low_dates.get(code), hist_lows.get(code), hist_low_refs.get(code))
            missing.append((code, str(row["MarketType"]), need_full))

    if not missing:
        return

    full_cnt = sum(1 for _, _, nf in missing if nf)
    workers = 4 if full_cnt >= 30 else 8
    print(f"금일 기준선 계산 중 ({len(missing)}종목, 전체재조회 {full_cnt}종목, workers={workers})...")
    cnt = {"STALE": 0, "FAIL": 0, "LITE": 0, "CORP": 0}
    err_samples = []

    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = [
            executor.submit(
                _calc_single_stock_levels,
                code, m_type,
                ks_map if m_type == "KOSPI" else kq_map,
                hist_lows.get(code), hist_low_refs.get(code), need_full,
                prev_trading_day, today_str, code in src_override,
            )
            for code, m_type, need_full in missing
        ]
        for fut in as_completed(futures):
            code, hl, info, status, err = fut.result()
            if status == "NEW_TODAY":
                short_hist_set.add(code)
                continue
            if status in ("STALE", "FAIL") or not info:
                retries[code] = retries.get(code, 0) + 1
                cnt["STALE" if status == "STALE" else "FAIL"] += 1
                if err and len(err_samples) < 3:
                    err_samples.append(f"{code}:{status}({err})")
                continue
            if hl and hl["low"] > 0:
                hist_lows[code] = hl["low"]
                hist_low_refs[code] = hl["ref"]
                if hl["full"] or code not in hist_low_dates:
                    hist_low_dates[code] = today_str
                if hl.get("corp_action"):
                    cnt["CORP"] += 1
            if status == "LITE":
                cnt["LITE"] += 1
            state["levels"][code] = info

    if err_samples:
        print(f"기준선 실패 샘플: {err_samples}")
    state["short_hist"] = sorted(short_hist_set)
    prev_hl = state.get("health") or {}
    top_cnt = int(df["InTop200"].astype(bool).sum()) if "InTop200" in df.columns else len(df)
    state["health"] = {
        "target_cnt": top_cnt,
        "levels_ok": len(state["levels"]),
        "lite_cnt": sum(1 for lv in state["levels"].values() if lv.get("lite")),
        "new_today_cnt": len(short_hist_set),
        "stale_cnt": prev_hl.get("stale_cnt", 0) + cnt["STALE"],
        "fail_cnt": prev_hl.get("fail_cnt", 0) + cnt["FAIL"],
        "corp_action_cnt": prev_hl.get("corp_action_cnt", 0) + cnt["CORP"],
    }


# ======================================================================
# 후속 트리거 (#4·#6·#7)
# ======================================================================
def evaluate_follow_up_setups(ctx, closing_mode=False):
    """장중: 무효화 + 진입 트리거 / 마감(closing_mode): 확정 종가 기준 무효화만 수행."""
    state = ctx["state"]
    setups = state.get("active_setups", {})
    if not setups:
        return 0

    webhook_url = ctx["webhook_url"]
    sched = ctx["sched"]
    hhmm = ctx["hhmm"]
    live_snapshots = ctx["live_snapshots"]
    today = state["date"]
    sent = 0
    to_remove = []
    near_close_hhmm = hhmm_add(sched["close_hhmm"], -15)

    for key, st in list(setups.items()):
        created = st["created_date"]
        if created == today:
            continue
        diff = get_trading_day_diff(state, created, today)
        if diff > CONFIG["SETUP_TRACK_DAYS"]:
            to_remove.append(key)
            continue

        code = _norm_code(st["code"])
        snap = live_snapshots.get(code)
        lv = state["levels"].get(code)
        if not snap or not lv or lv.get("lite"):
            continue

        c, o, h, l = snap["c"], snap["o"], snap["h"], snap["l"]
        ma20, rvol = snap["ma20"], snap["rvol"]
        sig_id, sig_label = st["sig_id"], st["sig_label"]
        name, market_type = st["name"], st["market"]
        close_txt = "확정 종가" if closing_mode else "종가 무렵 현재가"

        invalid_reason = None
        if sig_id == "NEW_4" and hhmm >= near_close_hhmm and c < ma20 * 0.97:
            invalid_reason = f"{close_txt}({int(c):,}원)가 20일선 3% 손절선({int(ma20 * 0.97):,}원)을 이탈했습니다."
        elif sig_id == "NEW_6" and l < st["setup_low"]:
            invalid_reason = f"당일 저가({int(l):,}원)가 급락일 저가({int(st['setup_low']):,}원)를 하향 이탈했습니다."
        elif sig_id == "NEW_7" and hhmm >= near_close_hhmm and c < ma20:
            invalid_reason = f"{close_txt}({int(c):,}원)가 20일 이동평균선({int(ma20):,}원)을 이탈했습니다."

        if invalid_reason:
            ok = send_individual_card(
                webhook_url, market_type,
                title=f"❌ [후속 시나리오 이탈] {name} ({code}) · {sig_label}",
                meaning=f"{created} 포착된 준비 시그널의 지지 기준선이 무너졌습니다.",
                action_guide=f"• **이탈 사유:** {invalid_reason}\n• **대응:** 관심종목에서 제외하고 신규 진입 보류",
                color=9807270,
                fields=[
                    {"name": "현재가 / 등락률", "value": f"{int(c):,}원 (`{snap['chg']:+.2f}%`)", "inline": True},
                    {"name": "경과 거래일", "value": f"D+{diff}일", "inline": True},
                ],
                mention=False,
            )
            if ok:
                setups.pop(key, None)
                sent += 1
                _checkpoint(state)
            continue

        if closing_mode:
            continue

        trigger_reason = None
        entry_stop = float(st["stop_price"])
        entry_target = float(st["target_price"])

        if sig_id == "NEW_4" and hhmm >= sched["after_30m"]:
            ref_pc = snap["ref_prev_close"]
            if c > ma20 and c > o and c > ref_pc:
                trigger_reason = f"20일선({int(ma20):,}원) 위 양봉 전환 및 전일 종가({int(ref_pc):,}원) 돌파 확인"
                entry_target = max(entry_target, c * 1.06)
            elif h > lv["prev_high"] and c > ma20:
                trigger_reason = f"20일선({int(ma20):,}원) 지지 속 직전 거래일 고가({int(lv['prev_high']):,}원) 돌파 확인"
                entry_target = max(entry_target, c * 1.06)
        elif sig_id == "NEW_6" and hhmm >= sched["after_30m"]:
            idx_chg = ctx["idx_chg_by_mkt"].get(market_type) if ctx["idx_valid"] else None
            if idx_chg is not None and idx_chg >= 0.3 and c > st["setup_high"] and c > o:
                trigger_reason = f"시장 지수 반등({idx_chg:+.2f}%)과 함께 급락일 고가({int(st['setup_high']):,}원) 돌파"
                entry_target = max(entry_target, c * 1.08)
        elif sig_id == "NEW_7" and hhmm >= sched["after_30m"]:
            if st["setup_hh120"] > 0 and c > st["setup_hh120"] and c > o and rvol >= 150.0:
                trigger_reason = f"거래량({rvol:,.0f}%)을 동반해 120일 신고가({int(st['setup_hh120']):,}원) 돌파"
                entry_stop = max(entry_stop, st["setup_hh120"] * 0.985)
                entry_target = max(entry_target, c * 1.12)

        if trigger_reason:
            ok = send_individual_card(
                webhook_url, market_type,
                title=f"🔔 [후속 진입 트리거 발동] {name} ({code}) · {sig_label}",
                meaning=f"{created} 포착된 주도주 후보가 실제 매수 진입 조건을 충족했습니다.",
                action_guide=(
                    f"• **발동 조건:** {trigger_reason}\n"
                    f"• **손절 / 목표:** 손절 `{int(entry_stop):,}원` / 1차 목표 `{int(entry_target):,}원`"
                ),
                color=3066993,
                fields=[
                    {"name": "현재가 / 등락률", "value": f"**{int(c):,}원** (`{snap['chg']:+.2f}%`)", "inline": True},
                    {"name": "경과 거래일", "value": f"D+{diff}일", "inline": True},
                ],
                mention=True,
            )
            if ok:
                setups.pop(key, None)
                append_signal_csv(
                    date_str=today, code=code, name=name, market=market_type,
                    sig_id=f"{sig_id}T", sig_label=f"{sig_label}(진입)",
                    entry_price=c, stop_price=entry_stop, target_price=entry_target,
                )
                sent += 1
                _checkpoint(state)

    for k in to_remove:
        setups.pop(k, None)
    return sent


# ======================================================================
# 기본 경보 다이제스트
# ======================================================================
def flush_basic_alerts(webhook_url, state, basic_alerts):
    if not basic_alerts:
        return 0
    sorted_alerts = sorted(basic_alerts, key=lambda x: (x.get("priority", 99), -abs(x.get("abs_chg", 0.0))))
    limit = CONFIG["MAX_INDIVIDUAL_BASIC_ALERTS"]
    direct_list, overflow_list = sorted_alerts[:limit], sorted_alerts[limit:]
    sent = 0

    for item in direct_list:
        ok = send_individual_card(
            webhook_url, item["market"],
            title=item["title"], meaning=item["meaning"], action_guide=item["guide"],
            color=item["color"], fields=item["fields"], mention=False,
        )
        if ok:
            for ev_key in item["commit_keys"]:
                commit_once(state, item["code"], ev_key)
            sent += 1
            _checkpoint(state)

    if overflow_list:
        summary_lines, included_items, total_len = [], [], 0
        for it in overflow_list:
            line = f"• **{it['title']}** — `{it['summary']}`"
            if total_len + len(line) + 2 > 3600:
                break
            summary_lines.append(line)
            included_items.append(it)
            total_len += len(line) + 1
        if included_items:
            ok = send_discord_embed(
                webhook_url,
                title=f"📦 [장중 기본 경보 요약 {len(included_items)}건]",
                description=(
                    "📖 **알림 의미:** 단시간 내 다수 종목에서 경보가 동시에 발생하여 알림 폭주를 막기 위해 요약 묶음으로 발송합니다.\n\n"
                    + "\n".join(summary_lines)
                ),
                color=15105570,
                mention=False,
            )
            if ok:
                for it in included_items:
                    for ev_key in it["commit_keys"]:
                        commit_once(state, it["code"], ev_key)
                sent += 1
                _checkpoint(state)
    return sent


# ======================================================================
# 종목별 처리 (스냅샷 → 기본 경보 → 신규 퀀트 시그널 → 배치 후보)
# ======================================================================
def _collect_basic_alerts(ctx, code, name, market_type, lv, snap, amount_uk, idx_chg):
    state = ctx["state"]
    basic_alerts = ctx["basic_alerts"]
    c, l, chg, rvol = snap["c"], snap["l"], snap["chg"], snap["rvol"]
    buffer_mult = ctx["buffer_mult"]
    lite_tag = " · 신규상장" if snap["lite"] else ""
    hist_low = _fnum(lv.get("hist_low"))
    prev_low = _fnum(lv.get("prev_low"))
    avg_vol_20 = _fnum(lv.get("avg_vol_20"))

    if hist_low > 0 and l <= hist_low * buffer_mult:
        if can_fire_once(state, code, "HIST_LOW"):
            status = "역사적 신저가 이탈!" if l < hist_low else "역사적 저점 근접!"
            basic_alerts.append({
                "priority": 3, "abs_chg": abs(chg),
                "code": code, "market": market_type, "commit_keys": ["HIST_LOW"],
                "title": f"🌋 [역사적 저점] {name} ({code}) · {status}",
                "summary": f"{int(c):,}원 ({chg:+.2f}%) · 저점 {int(hist_low):,}원",
                "meaning": "상장 이후 장기 최저가(최대 약 12년 기준) 영역에 도달했습니다. 장기 하락 추세의 마지막 바닥 지지 여부를 시험하는 구간입니다.",
                "guide": (
                    "1) 유상증자·실적 쇼크 등 기업 펀더멘털 훼손 공시 여부 먼저 확인\n"
                    "2) 떨어지는 칼날 즉시 매수 금지 — 거래량 동반 양봉 전환 확인 전까지 관망\n"
                    f"3) 종가 기준 장기 최저가(**{int(hist_low):,}원**) 이탈 시 추가 하방 열림 주의"
                ),
                "color": 9323693,
                "fields": [
                    {"name": "현재가 (장중저가)", "value": f"{int(c):,}원 ({int(l):,}원)", "inline": True},
                    {"name": "장기 역사적 저점", "value": f"**{int(hist_low):,}원**", "inline": True},
                    {"name": "등락률 / 거래대금", "value": f"{chg:+.2f}% / {amount_uk:,}억", "inline": True},
                ],
            })
    elif (
        prev_low > 0
        and l <= prev_low * buffer_mult
        and chg <= CONFIG["MIN_DROP_FOR_PREV_LOW"]
        and amount_uk >= CONFIG["MIN_AMOUNT_FOR_PREV_LOW_UK"]
    ):
        if can_fire_once(state, code, "PREV_LOW"):
            status = "지지선 하향 이탈" if l < prev_low else "지지선 터치 근접"
            basic_alerts.append({
                "priority": 6, "abs_chg": abs(chg),
                "code": code, "market": market_type, "commit_keys": ["PREV_LOW"],
                "title": f"⚓ [스윙 전저점(10봉)] {name} ({code}) · {status}",
                "summary": f"{int(c):,}원 ({chg:+.2f}%) · 지지선 {int(prev_low):,}원",
                "meaning": "최근 150거래일 내 좌우 10봉 기준 의미 있는 스윙 바닥(직전 지지선)에 닿았습니다. 기술적 반등과 추세 이탈이 갈리는 자리입니다.",
                "guide": (
                    f"1) 지지선(**{int(prev_low):,}원**) 부근에서 하락이 멈추고 아래꼬리·양봉이 나오는지 관찰\n"
                    "2) 반등 확인 시 단기 반등 노림 가능 (종가 기준 전저점 이탈 시 즉시 손절)\n"
                    "3) 거래량을 동반한 장대음봉으로 깰 경우 투매 확산 주의"
                ),
                "color": 15965202,
                "fields": [
                    {"name": "현재가 (장중저가)", "value": f"{int(c):,}원 ({int(l):,}원)", "inline": True},
                    {"name": "직전 전저점", "value": f"**{int(prev_low):,}원**", "inline": True},
                    {"name": "등락률 / 거래대금", "value": f"{chg:+.2f}% / {amount_uk:,}억", "inline": True},
                ],
            })

    if avg_vol_20 > 0 and amount_uk >= CONFIG["MIN_TRADE_AMOUNT_UK"] and rvol >= CONFIG["VOL_SURGE_PCT"]:
        if can_fire_once(state, code, "VOL_SURGE"):
            if chg >= 0:
                title = f"🚀 [매수 수급폭발] {name} ({code}){lite_tag}"
                meaning = f"장중 거래량 곡선 대비 **{rvol:,.0f}%**의 강한 매수 수급이 유입되며 주가를 끌어올리는 신호입니다."
                guide = (
                    "1) 뉴스·공시·테마 등 수급이 쏠린 핵심 재료 확인\n"
                    "2) 급등 추격 매수보다 당일 양봉 중심값 지지 여부 확인 후 눌림목 대기\n"
                    "3) 장 후반 윗꼬리가 길어지며 상승폭을 반납하면 단기 차익실현 경계"
                )
                color = 3066993
            else:
                title = f"🌊 [투매 거래폭발] {name} ({code}){lite_tag}"
                meaning = f"장중 거래량 곡선 대비 **{rvol:,.0f}%**의 대량 매도 물량이 쏟아지며 투매가 발생하는 경보입니다."
                guide = (
                    "1) 악재 공시(유증·실적 부진·외국인/기관 대량 이탈) 즉시 체크\n"
                    "2) 투매 진행 중 섣부른 물타기 금지 — 거래량 감소 및 바닥 다지기 확인\n"
                    "3) 보유 종목이라면 본인의 손절 기준선 이탈 여부 점검"
                )
                color = 3447003
            basic_alerts.append({
                "priority": 5, "abs_chg": abs(chg),
                "code": code, "market": market_type, "commit_keys": ["VOL_SURGE"],
                "title": title,
                "summary": f"{int(c):,}원 ({chg:+.2f}%) · RVOL {rvol:,.0f}% ({amount_uk:,}억)",
                "meaning": meaning,
                "guide": guide,
                "color": color,
                "fields": [
                    {"name": "현재가 (등락률)", "value": f"{int(c):,}원 (**{chg:+.2f}%**)", "inline": True},
                    {"name": "거래량 폭발률", "value": f"**{rvol:,.0f}%**", "inline": True},
                    {"name": "누적 거래대금", "value": f"{amount_uk:,}억 원", "inline": True},
                ],
            })

    passed_drops = [t for t in sorted(CONFIG["THRESHOLDS"]) if chg <= t]
    if passed_drops:
        deepest = passed_drops[0]
        if can_fire_once(state, code, f"DROP_{deepest}"):
            if deepest <= -15.0:
                title, color, prio = f"🧨 [-15% 초급락 경보] {name} ({code}){lite_tag}", 10038562, 1
            elif deepest <= -10.0:
                title, color, prio = f"🔥 [-10% 폭락 경보] {name} ({code}){lite_tag}", 15158332, 2
            else:
                title, color, prio = f"📉 [-5% 급락 알림] {name} ({code}){lite_tag}", 15105570, 4
            idx_txt = f"{idx_chg:+.2f}%" if idx_chg is not None else "조회대기"
            basic_alerts.append({
                "priority": prio, "abs_chg": abs(chg),
                "code": code, "market": market_type,
                "commit_keys": [f"DROP_{t}" for t in passed_drops],
                "title": title,
                "summary": f"{int(c):,}원 ({chg:.2f}%) · 거래대금 {amount_uk:,}억",
                "meaning": f"공식 기준가(전일 종가) 대비 **{deepest:.0f}%** 이상 급락하며 단기 과매도 구간에 진입했습니다.",
                "guide": (
                    f"1) 소속 지수({idx_txt}) 동반 급락인지, 개별 기업 악재인지 먼저 구분\n"
                    "2) 과매도 반등을 노릴 경우 장 막판 투매 진정 확인 후 소액 분할만 고려\n"
                    "3) 반등 없이 당일 저가 부근으로 마감 시 익일 추가 갭하락 가능성 대비"
                ),
                "color": color,
                "fields": [
                    {"name": "현재가", "value": f"{int(c):,}원", "inline": True},
                    {"name": "등락률", "value": f"**{chg:.2f}%**", "inline": True},
                    {"name": "거래대금", "value": f"{amount_uk:,}억 원", "inline": True},
                ],
            })


def _run_quant_signals(ctx, code, name, market_type, lv, snap, amount_uk):
    state = ctx["state"]
    webhook_url = ctx["webhook_url"]
    is_after_1h = ctx["is_after_1h"]
    c, o, h, l = snap["c"], snap["o"], snap["h"], snap["l"]
    chg, clv, rvol, amt = snap["chg"], snap["clv"], snap["rvol"], snap["amt"]
    ma20, ma60, ma120, hh20 = snap["ma20"], snap["ma60"], snap["ma120"], snap["hh20"]
    avg_vol_20 = lv["avg_vol_20"]

    # --- [신규 1] 전저점 스윕 리클레임 ---
    pl = lv["sweep_pl"]
    if is_after_1h and pl > 0:
        target_1 = ma20 if ma20 > c * 1.03 else max(hh20, lv["hh60"])
        rr_1 = ((target_1 - c) / (c - l)) if (c > l and target_1 > c) else 0.0
        if (
            pl * 0.97 <= l < pl
            and c >= pl * 1.005
            and c > o
            and clv >= 0.6
            and rvol >= 150.0
            and rr_1 >= 2.0
            and can_fire_cooldown(state, code, "NEW_1_SWEEP")
        ):
            ok = send_individual_card(
                webhook_url, market_type,
                title=f"🪝 [전저점 스윕 리클레임] {name} ({code})",
                meaning=f"주요 전저점(**{int(pl):,}원**)을 장중 일시 이탈해 손절 물량을 털어낸 뒤, 거래량을 실어 지지선 위로 강하게 말아 올린 반등 시그널입니다.",
                action_guide=(
                    f"• **진입:** 알림 시점 계획 물량의 **1/2 진입** → 종가가 전저점(**{int(pl):,}원**) 위 마감 시 나머지 진입\n"
                    f"• **손절 / 목표:** 당일 저가(**{int(l):,}원**) 이탈 시 손절 / 1차 목표 **{int(target_1):,}원** (손익비 `1:{rr_1:.1f}`)\n"
                    "• **무효 조건:** 장 마감 전 전저점 아래로 다시 밀리면 시나리오 폐기"
                ),
                color=2067276,
                fields=[
                    {"name": "현재가 / 전저점", "value": f"**{int(c):,}원** / {int(pl):,}원", "inline": True},
                    {"name": "손절 / 1차목표", "value": f"{int(l):,}원 / {int(target_1):,}원", "inline": True},
                    {"name": "RVOL / CLV", "value": f"{rvol:,.0f}% / {clv:.2f}", "inline": True},
                ],
                mention=True,
            )
            if ok:
                commit_cooldown(state, code, "NEW_1_SWEEP")
                record_today_signal(
                    state, code, name, market_type, "NEW_1", "1.스윕리클레임",
                    entry_price=c, stop_price=l, target_price=target_1,
                    buy_zone=f"{int(pl):,}~{int(c):,}원",
                    log_csv=True,
                )
                ctx["sent_count"] += 1
                _checkpoint(state)

    # --- [신규 2 & 3] 60·120일선 첫 돌파 & 일목 구름대 상단 첫 돌파 ---
    r_line = max(ma60, ma120)
    cond_2 = (
        is_after_1h
        and lv["ma_base_ok"]
        and c > r_line * 1.01
        and chg >= 3.0
        and clv >= 0.7
        and rvol >= 200.0
        and amt >= CONFIG["BREAKOUT_MIN_AMOUNT_KRW"]
        and lv["ma120_20"] > 0
        and (ma120 / lv["ma120_20"]) >= 0.97
    )
    top_cloud = lv["ichimoku_top"]
    t_today = (max(lv["hh8"], h) + min(lv["ll8"], l)) / 2.0
    k_today = (max(lv["hh25"], h) + min(lv["ll25"], l)) / 2.0
    cond_3 = (
        is_after_1h
        and top_cloud > 0
        and lv["ichimoku_clear_20"]
        and c > top_cloud * 1.01
        and t_today >= k_today
        and c > lv["c_25_ago"]
        and chg >= 2.5
        and clv >= 0.6
        and rvol >= 180.0
        and amt >= CONFIG["BREAKOUT_MIN_AMOUNT_KRW"]
    )
    stop_2 = _calc_breakout_stop(c, r_line)
    stop_3 = _calc_breakout_stop(c, top_cloud)
    stop_23 = _calc_breakout_stop(c, min(r_line, top_cloud))
    target_2 = _calc_breakout_target(c, stop_2, lv["hh120"], lv["hh240"])
    target_3 = _calc_breakout_target(c, stop_3, lv["hh120"], lv["hh240"])
    target_23 = _calc_breakout_target(c, stop_23, lv["hh120"], lv["hh240"])

    ok2 = cond_2 and can_fire_cooldown(state, code, "NEW_2_MABREAK")
    ok3 = cond_3 and can_fire_cooldown(state, code, "NEW_3_CLOUD")

    if ok2 and ok3:
        sent_ok = send_individual_card(
            webhook_url, market_type,
            title=f"⚔️ [이중 돌파: 이평선+구름대] {name} ({code})",
            meaning="장기 저항선(60·120일선)과 일목균형표 구름대 상단을 거래량을 동반해 동시에 돌파한 강력한 추세 전환 시그널입니다.",
            action_guide=(
                "• **진입:** 장 마감 40분 전에도 돌파선 위 유지 시 **1/3 진입**, 나머지는 1~3일 내 돌파선 리테스트 때 분할\n"
                f"• **손절:** 종가 기준 손절가(**{int(stop_23):,}원**, 돌파선 -1.5% 또는 -7% 중 높은 값) 이탈 시 손절\n"
                f"• **목표:** 1차 목표(**{int(target_23):,}원**) 절반 익절 후 나머지는 20일선 이탈까지 보유"
            ),
            color=15844367,
            fields=[
                {"name": "현재가 (등락률)", "value": f"**{int(c):,}원** (`{chg:+.2f}%`)", "inline": True},
                {"name": "돌파 기준 (이평/구름)", "value": f"{int(r_line):,} / {int(top_cloud):,}원", "inline": True},
                {"name": "손절 / 1차목표", "value": f"{int(stop_23):,} / {int(target_23):,}원", "inline": True},
            ],
            mention=True,
        )
        if sent_ok:
            commit_cooldown(state, code, "NEW_2_MABREAK")
            record_today_signal(
                state, code, name, market_type, "NEW_2", "2.이평돌파",
                entry_price=c, stop_price=stop_23, target_price=target_23,
                buy_zone=f"{int(r_line):,}~{int(c):,}원",
                log_csv=True,
            )
            commit_cooldown(state, code, "NEW_3_CLOUD")
            record_today_signal(
                state, code, name, market_type, "NEW_3", "3.구름돌파",
                entry_price=c, stop_price=stop_23, target_price=target_23,
                buy_zone=f"{int(top_cloud):,}~{int(c):,}원",
                log_csv=True,
            )
            ctx["sent_count"] += 1
            _checkpoint(state)
    elif ok2:
        sent_ok = send_individual_card(
            webhook_url, market_type,
            title=f"📈 [60·120일선 첫 돌파] {name} ({code})",
            meaning=f"오랜 기간 저항으로 작용하던 60·120일선(**{int(r_line):,}원**)을 거래량을 실어 처음 뚫어낸 추세 전환 초입 시그널입니다.",
            action_guide=(
                f"• **진입:** 장 마감 40분 전에도 **{int(r_line):,}원** 위 유지 시 **1/3 진입**, 나머지는 1~3일 내 리테스트 때 분할\n"
                f"• **손절:** 종가 기준 손절가(**{int(stop_2):,}원**, 돌파선 -1.5% 또는 -7% 중 높은 값) 이탈 시 손절\n"
                f"• **목표:** 1차 목표(**{int(target_2):,}원**) 절반 익절 후 20일선 이탈까지 추세 추종"
            ),
            color=3066993,
            fields=[
                {"name": "현재가 (등락률)", "value": f"**{int(c):,}원** (`{chg:+.2f}%`)", "inline": True},
                {"name": "RVOL / 거래대금", "value": f"{rvol:,.0f}% / {amount_uk:,}억", "inline": True},
                {"name": "손절 / 1차목표", "value": f"{int(stop_2):,} / {int(target_2):,}원", "inline": True},
            ],
            mention=True,
        )
        if sent_ok:
            commit_cooldown(state, code, "NEW_2_MABREAK")
            record_today_signal(
                state, code, name, market_type, "NEW_2", "2.이평돌파",
                entry_price=c, stop_price=stop_2, target_price=target_2,
                buy_zone=f"{int(r_line):,}~{int(c):,}원",
                log_csv=True,
            )
            ctx["sent_count"] += 1
            _checkpoint(state)
    elif ok3:
        sent_ok = send_individual_card(
            webhook_url, market_type,
            title=f"⛅ [일목 구름대 첫 돌파] {name} ({code})",
            meaning=f"일목균형표 구름대 상단(**{int(top_cloud):,}원**)을 첫 돌파하고 전환선≥기준선·후행스팬 주가 위 조건까지 충족한 상승 진입 신호입니다.",
            action_guide=(
                f"• **진입:** 종가가 구름대 상단(**{int(top_cloud):,}원**) 위로 확정될 때 종가 매수 또는 익일 리테스트 진입\n"
                f"• **손절:** 종가 기준 손절가(**{int(stop_3):,}원**, 돌파선 -1.5% 또는 -7% 중 높은 값) 이탈 시 손절\n"
                f"• **목표 / 청산:** 1차 목표(**{int(target_3):,}원**) / 일목 기준선(**{int(k_today):,}원**) 이탈까지 보유"
            ),
            color=1752220,
            fields=[
                {"name": "현재가 (등락률)", "value": f"**{int(c):,}원** (`{chg:+.2f}%`)", "inline": True},
                {"name": "RVOL / 거래대금", "value": f"{rvol:,.0f}% / {amount_uk:,}억", "inline": True},
                {"name": "손절 / 1차목표", "value": f"{int(stop_3):,} / {int(target_3):,}원", "inline": True},
            ],
            mention=True,
        )
        if sent_ok:
            commit_cooldown(state, code, "NEW_3_CLOUD")
            record_today_signal(
                state, code, name, market_type, "NEW_3", "3.구름돌파",
                entry_price=c, stop_price=stop_3, target_price=target_3,
                buy_zone=f"{int(top_cloud):,}~{int(c):,}원",
                log_csv=True,
            )
            ctx["sent_count"] += 1
            _checkpoint(state)

    # --- [신규 4] 정배열 20일선 첫 눌림 (준비 신호: 트리거 발동 시 CSV 기록) ---
    dd_from_hh20 = ((c / hh20) - 1.0) * 100.0 if hh20 > 0 else 0.0
    if (
        ma20 > ma60 > ma120
        and ma20 > lv["ma20_5"]
        and ma60 > lv["ma60_10"]
        and lv["hh19"] >= lv["hh60"]
        and -12.0 <= dd_from_hh20 <= -4.0
        and l <= ma20 * 1.01
        and c >= ma20 * 0.985
        and lv["vol_3d_avg"] <= avg_vol_20 * 0.70
        and rvol <= 100.0
        and lv["min_chg_4d"] > -5.0
        and chg > -5.0
        and not lv["ma20_touch_10d"]
        and can_fire_cooldown(state, code, "NEW_4_MA20PULL")
    ):
        sent_ok = send_individual_card(
            webhook_url, market_type,
            title=f"🎯 [정배열 20일선 첫 눌림] {name} ({code})",
            meaning=f"우상향 정배열 종목이 거래량을 줄이며 20일 생명선(**{int(ma20):,}원**)에 처음 닿은 건강한 조정 구간입니다.",
            action_guide=(
                f"• **진입:** 지금은 **준비 신호** ({CONFIG['SETUP_TRACK_DAYS']}거래일간 자동 추적됨) — 20일선 위 양봉 전환 또는 전일 고가 돌파 시 트리거 알림 발송\n"
                f"• **손절:** 종가 기준 20일선 3% 이탈(**{int(ma20 * 0.97):,}원**) 시 손절\n"
                f"• **목표:** 직전 고점(**{int(hh20):,}원**)에서 절반 익절 후 돌파 시 나머지 보유"
            ),
            color=5763719,
            fields=[
                {"name": "현재가 / 20일선", "value": f"**{int(c):,}원** / {int(ma20):,}원", "inline": True},
                {"name": "고점대비 / RVOL", "value": f"{dd_from_hh20:.1f}% / {rvol:,.0f}%", "inline": True},
                {"name": "손절 / 전고점목표", "value": f"{int(ma20 * 0.97):,} / {int(hh20):,}원", "inline": True},
            ],
            mention=True,
        )
        if sent_ok:
            commit_cooldown(state, code, "NEW_4_MA20PULL")
            record_today_signal(
                state, code, name, market_type, "NEW_4", "4.20일선눌림",
                entry_price=c, stop_price=ma20 * 0.97, target_price=hh20,
                buy_zone=f"{int(ma20 * 0.99):,}~{int(ma20 * 1.01):,}원",
                log_csv=False,
            )
            register_active_setup(
                state, code, name, market_type, "NEW_4", "4.20일선눌림",
                setup_high=h, setup_low=l, setup_hh120=lv["hh120"],
                stop_price=ma20 * 0.97, target_price=hh20,
            )
            ctx["sent_count"] += 1
            _checkpoint(state)

    # --- [신규 5] 기준봉 중심값 눌림 ---
    cb = lv.get("candle_b")
    if cb:
        mid = cb["mid"]
        if (
            l <= mid * 1.02
            and c >= mid * 0.99
            and lv["prev_vol"] <= cb["vol"] * 0.40
            and rvol <= 100.0
            and c > ma60
            and can_fire_cooldown(state, code, "NEW_5_MIDPULL")
        ):
            sent_ok = send_individual_card(
                webhook_url, market_type,
                title=f"🕯️ [기준봉 중심값 눌림] {name} ({code})",
                meaning=f"최근 {CONFIG['CANDLE_B_MIN_AMOUNT_KRW'] // 100_000_000:,}억 이상 대량 거래를 동반한 장대양봉(기준봉)의 중심값(**{int(mid):,}원**) 지지선까지 거래량이 마르며 눌린 자리입니다.",
                action_guide=(
                    f"• **진입:** 중심값 부근(**{int(mid):,} ~ {int(mid * 1.02):,}원**)에서 **2회 분할 매수**\n"
                    f"• **손절:** 종가 기준 기준봉 시가(**{int(cb['open']):,}원**) 이탈 시 즉시 손절\n"
                    f"• **목표:** 기준봉 고가(**{int(cb['high']):,}원**) 재돌파 시 절반 익절, 나머지는 5일선 이탈까지 보유"
                ),
                color=10181046,
                fields=[
                    {"name": "현재가 / 중심값", "value": f"**{int(c):,}원** / {int(mid):,}원", "inline": True},
                    {"name": "기준봉 시가(손절)", "value": f"{int(cb['open']):,}원", "inline": True},
                    {"name": "기준봉 고가(목표)", "value": f"{int(cb['high']):,}원", "inline": True},
                ],
                mention=True,
            )
            if sent_ok:
                commit_cooldown(state, code, "NEW_5_MIDPULL")
                record_today_signal(
                    state, code, name, market_type, "NEW_5", "5.기준봉중심눌림",
                    entry_price=c, stop_price=cb["open"], target_price=cb["high"],
                    buy_zone=f"{int(mid):,}~{int(mid * 1.02):,}원",
                    log_csv=True,
                )
                ctx["sent_count"] += 1
                _checkpoint(state)


def _collect_batch_candidates(ctx, code, name, market_type, lv, snap, amount_uk, idx_chg):
    state = ctx["state"]
    if not ctx["idx_valid"] or idx_chg is None:
        return
    c, o, h, l = snap["c"], snap["o"], snap["h"], snap["l"]
    chg, clv, rvol, amt = snap["chg"], snap["clv"], snap["rvol"], snap["amt"]
    ma20, ma60 = snap["ma20"], snap["ma60"]

    # #6 지수 급락일 역행 강세
    if (
        idx_chg <= -1.5
        and 2.0 <= chg < 15.0
        and c > o
        and clv >= 0.6
        and rvol >= 130.0
        and amt >= CONFIG["DEFIANT_MIN_AMOUNT_KRW"]
        and c > ma60
        and can_fire_cooldown(state, code, "NEW_6_DEFIANT")
    ):
        ctx["batch_6"].append({
            "code": code, "name": name, "market": market_type,
            "c": c, "l": l, "h": h, "hh120": lv["hh120"],
            "chg": chg, "idx_chg": idx_chg,
            "excess": chg - idx_chg, "rvol": rvol, "amount_uk": amount_uk,
        })

    # #7 RS 라인 120일 신고가 선행 (당일 양봉 + 상승 + 캔들 상단 + 거래량 동반 필수)
    rs_today = snap["rs_today"]
    if (
        lv.get("rs_valid")
        and rs_today > 0
        and lv["max_rs_120"] > 0
        and rs_today > lv["max_rs_120"]
        and not lv["rs_new_10d"]
        and (0.90 * lv["hh120"]) <= c < lv["hh120"]
        and c > o
        and chg > 0.0
        and clv >= 0.5
        and rvol >= 120.0
        and c > ma60
        and ma60 >= lv["ma60_10"]
    ):
        rs_20_growth = ((rs_today / lv["rs_20_ago"]) - 1.0) * 100.0 if lv["rs_20_ago"] > 0 else 0.0
        ctx["batch_7"].append({
            "code": code, "name": name, "market": market_type,
            "c": c, "l": l, "h": h, "ma20": ma20, "hh120": lv["hh120"],
            "chg": chg, "rs_growth": rs_20_growth, "amount_uk": amount_uk,
        })


def _process_stock(ctx, row):
    state = ctx["state"]
    code = _norm_code(row["Code"])
    name = str(row["Name"])
    market_type = str(row["MarketType"])
    in_top200 = bool(row["InTop200"]) if "InTop200" in row else True

    c = _row_float(row, "Close")
    v = _row_float(row, "Volume")
    if c <= 0 or v <= 0:
        return
    lv = state["levels"].get(code)
    if not lv:
        return
    is_lite = bool(lv.get("lite"))
    lv_prev_close = _fnum(lv.get("prev_close"))

    naver_prev = _row_float(row, "NaverPrevClose")
    if naver_prev > 0 and lv_prev_close > 0 and abs(naver_prev - lv_prev_close) / lv_prev_close > CONFIG["PRICE_BASIS_MISMATCH_PCT"] / 100.0:
        for key in ("hist_lows", "hist_low_dates", "hist_low_refs", "levels"):
            state.get(key, {}).pop(code, None)
        retries = state.setdefault("level_retries", {})
        retries[code] = retries.get(code, 0) + 1
        state.setdefault("level_src_override", {})[code] = state["date"]
        ctx["basis_mismatch"].append(f"{name}({code}) 일봉 {int(lv_prev_close):,} vs 네이버 {int(naver_prev):,}")
        return

    api_base_p = _fnum(ctx["base_prices"].get(code))
    listing_close = _row_float(row, "ListingClose")
    api_confirmed = api_base_p > 0 and naver_prev > 0 and abs(api_base_p - naver_prev) / naver_prev <= 0.005
    if api_base_p > 0 and lv_prev_close > 0 and (abs(api_base_p - lv_prev_close) / lv_prev_close <= 0.025 or api_confirmed):
        ref_prev_close = api_base_p
    elif listing_close > 0 and lv_prev_close > 0 and abs(listing_close - lv_prev_close) / lv_prev_close <= 0.015:
        ref_prev_close = listing_close
    else:
        ref_prev_close = lv_prev_close

    o = _row_float(row, "Open") or c
    h = max(_row_float(row, "High") or c, c, o)
    l = min(_row_float(row, "Low") or c, c, o)
    chg = ((c - ref_prev_close) / ref_prev_close) * 100.0 if ref_prev_close > 0 else _row_float(row, "ChagesRatio")

    raw_amt = _row_float(row, "Amount")
    amt = raw_amt if raw_amt > 0 else ((h + l + c) / 3.0) * v
    amount_uk = int(amt / 100_000_000)
    clv = ((c - l) / (h - l)) if h > l else 0.5

    avg_vol_20 = _fnum(lv.get("avg_vol_20"))
    expected_vol = avg_vol_20 * ctx["elapsed_ratio"]
    rvol = (v / expected_vol * 100.0) if expected_vol > 0 else 0.0

    if is_lite:
        ma5 = ma20 = ma60 = ma120 = 0.0
    else:
        ma5 = (lv["sum_c_4"] + c) / 5.0
        ma20 = (lv["sum_c_19"] + c) / 20.0
        ma60 = (lv["sum_c_59"] + c) / 60.0
        ma120 = (lv["sum_c_119"] + c) / 120.0
    hh20 = max(_fnum(lv.get("hh19")), h)
    c5 = _fnum(lv.get("c_5_ago"))
    chg_5d = ((c / c5) - 1.0) * 100.0 if c5 > 0 else 0.0

    idx_chg = ctx["idx_chg_by_mkt"].get(market_type) if ctx["idx_valid"] else None
    idx_live = ctx["idx_live_by_mkt"].get(market_type, 0.0) if ctx["idx_valid"] else 0.0
    rs_today = (c / idx_live) if idx_live > 0 else 0.0

    snap = {
        "o": o, "h": h, "l": l, "c": c, "v": v, "amt": amt,
        "chg": chg, "chg_5d": chg_5d, "clv": clv, "rvol": rvol,
        "ma5": ma5, "ma20": ma20, "ma60": ma60, "ma120": ma120,
        "hh20": hh20, "rs_today": rs_today, "ref_prev_close": ref_prev_close,
        "lite": is_lite,
    }
    ctx["live_snapshots"][code] = snap

    if not in_top200:
        return
    if not is_lite and avg_vol_20 > 0:
        ctx["curve_v"] += v
        ctx["curve_b"] += avg_vol_20
        ctx["curve_n"] += 1

    if ctx["is_intraday"]:
        _collect_basic_alerts(ctx, code, name, market_type, lv, snap, amount_uk, idx_chg)
    if is_lite or _fnum(lv.get("adv20")) < CONFIG["MIN_ADV20_KRW"]:
        return
    if ctx["is_intraday"]:
        _run_quant_signals(ctx, code, name, market_type, lv, snap, amount_uk)
    if ctx["collect_batch"]:
        _collect_batch_candidates(ctx, code, name, market_type, lv, snap, amount_uk, idx_chg)


# ======================================================================
# 정시 배치 (#6 · #7) · 마감 브리핑 (#8)
# ======================================================================
def _time_label(ctx):
    return "장 마감 확정 기준" if not ctx["is_intraday"] else f"{ctx['quote_dt'].strftime('%H:%M')} 기준"


def send_batch_6(ctx, slot_6):
    state = ctx["state"]
    if not ctx["idx_valid"] or not slot_6 or not can_fire_once(state, "MARKET", slot_6):
        return 0
    cands = [it for it in ctx["batch_6"] if can_fire_cooldown(state, it["code"], "NEW_6_DEFIANT")]
    if not cands:
        return 0
    ks_chg, kq_chg = ctx["idx_chg_by_mkt"]["KOSPI"], ctx["idx_chg_by_mkt"]["KOSDAQ"]
    top5 = sorted(cands, key=lambda x: x["excess"], reverse=True)[:5]
    lines = []
    for item in top5:
        m_badge = "🔵" if item["market"] == "KOSPI" else "🟠"
        lines.append(
            f"{m_badge} **{item['name']} ({item['code']})** | 현재가 `{int(item['c']):,}원` (`{item['chg']:+.2f}%`)\n"
            f"└ 지수대비 초과수익 **`{item['excess']:+.2f}%p`** | 급락일 고가 `{int(item['h']):,}원` / 저가 `{int(item['l']):,}원`"
        )
    sent_ok = send_discord_embed(
        ctx["webhook_url"],
        title=f"🛡️ [지수 급락일 역행 강세주 TOP {len(top5)}] ({_time_label(ctx)})",
        description=(
            f"📖 **알림 의미:** 코스피(`{ks_chg:+.2f}%`)·코스닥(`{kq_chg:+.2f}%`) 급락 속 수급이 쏠리는 주도주 후보입니다.\n\n"
            + "\n\n".join(lines)
        ),
        color=15844367,
        fields=[{
            "name": "🧭 지금 해야 할 행동 / 체크포인트",
            "value": (
                f"1) **당일 추격 매수 금지** ({CONFIG['SETUP_TRACK_DAYS']}거래일간 자동 추적됨) — 익일 이후 지수 양봉 전환 + 급락일 고가 돌파 시 트리거 발송\n"
                "2) **손절 기준:** 급락일 당일 저가 이탈 시 시나리오 자동 폐기"
            ),
            "inline": False,
        }],
        mention=True,
    )
    if not sent_ok:
        return 0
    commit_once(state, "MARKET", slot_6)
    for item in top5:
        commit_cooldown(state, item["code"], "NEW_6_DEFIANT")
        record_today_signal(
            state, item["code"], item["name"], item["market"], "NEW_6", "6.지수역행강세",
            entry_price=item["c"], stop_price=item["l"], target_price=item["h"] * 1.08,
            buy_zone=f"{int(item['h']):,}원 돌파 시",
            log_csv=False,
        )
        register_active_setup(
            state, item["code"], item["name"], item["market"], "NEW_6", "6.지수역행강세",
            setup_high=item["h"], setup_low=item["l"], setup_hh120=item["hh120"],
            stop_price=item["l"], target_price=item["h"] * 1.08,
        )
    _checkpoint(state)
    return 1


def send_batch_7(ctx):
    state = ctx["state"]
    if not ctx["idx_valid"] or not ctx["batch_7"] or not can_fire_once(state, "MARKET", "BATCH_7_CLOSING_RS"):
        return 0
    valid_7 = [it for it in ctx["batch_7"] if can_fire_cooldown(state, it["code"], "NEW_7_RS")]
    top5 = sorted(valid_7, key=lambda x: x["rs_growth"], reverse=True)[:5]
    if not top5:
        return 0
    lines = []
    for item in top5:
        m_badge = "🔵" if item["market"] == "KOSPI" else "🟠"
        gap_hh = ((item["c"] / item["hh120"]) - 1.0) * 100.0 if item["hh120"] > 0 else 0.0
        lines.append(
            f"{m_badge} **{item['name']} ({item['code']})** | 현재가 `{int(item['c']):,}원` (`{item['chg']:+.2f}%`)\n"
            f"└ RS 20일 변화율 **`{item['rs_growth']:+.1f}%`** | 120일고점 `{int(item['hh120']):,}원` (`{gap_hh:.1f}%`) | 20일선 `{int(item['ma20']):,}원`"
        )
    sent_ok = send_discord_embed(
        ctx["webhook_url"],
        title=f"👑 [RS 라인 신고가 선행 TOP {len(top5)}] ({_time_label(ctx)})",
        description=(
            "📖 **알림 의미:** 주가는 아직 120일 전고점 아래에 있지만, 시장(지수) 대비 상대강도(RS)가 먼저 120일 신고가를 돌파한 차기 주도주 후보입니다.\n\n"
            + "\n\n".join(lines)
        ),
        color=3447003,
        fields=[{
            "name": "🧭 지금 해야 할 행동 / 체크포인트",
            "value": (
                f"1) **주도주 후보 편입 신호** ({CONFIG['SETUP_TRACK_DAYS']}거래일간 자동 추적됨) — 거래량 동반 120일 고점 돌파 시 트리거 알림 발송\n"
                "2) **손절 기준:** 종가 기준 20일 이동평균선 이탈 시 자동 폐기"
            ),
            "inline": False,
        }],
        mention=True,
    )
    if not sent_ok:
        return 0
    commit_once(state, "MARKET", "BATCH_7_CLOSING_RS")
    for item in top5:
        commit_cooldown(state, item["code"], "NEW_7_RS")
        record_today_signal(
            state, item["code"], item["name"], item["market"], "NEW_7", "7.RS신고가선행",
            entry_price=item["c"], stop_price=item["ma20"], target_price=item["hh120"],
            buy_zone=f"20일선({int(item['ma20']):,}원) 눌림 or {int(item['hh120']):,}원 돌파",
            log_csv=False,
        )
        register_active_setup(
            state, item["code"], item["name"], item["market"], "NEW_7", "7.RS신고가선행",
            setup_high=item["h"], setup_low=item["l"], setup_hh120=item["hh120"],
            stop_price=item["ma20"], target_price=item["hh120"],
        )
    _checkpoint(state)
    return 1


def _weekly_summary_due(state):
    today_dt = datetime.strptime(state["date"], "%Y-%m-%d")
    iso = today_dt.isocalendar()
    cur_key = f"{iso[0]}-W{iso[1]:02d}"
    sent_key = state.get("weekly_sent_week", "")
    if today_dt.weekday() == 4:
        return (sent_key != cur_key), cur_key
    t_dates = state.get("trading_dates", [])
    if len(t_dates) >= 2:
        prev_iso = datetime.strptime(t_dates[-2], "%Y-%m-%d").isocalendar()
        prev_key = f"{prev_iso[0]}-W{prev_iso[1]:02d}"
        if prev_key != cur_key and sent_key not in (prev_key, cur_key):
            return True, prev_key
    return False, cur_key


def send_closing_briefing(ctx):
    state = ctx["state"]
    if not can_fire_once(state, "MARKET", "BATCH_8_CLOSING"):
        return 0
    idx_valid = ctx["idx_valid"]
    live_snapshots = ctx["live_snapshots"]
    base_scores = {"NEW_1": 30, "NEW_2": 30, "NEW_3": 25, "NEW_6": 25, "NEW_4": 20, "NEW_5": 20, "NEW_7": 15}
    scored_list = []
    closing_validated_map = {}

    for code, info in state.get("today_signals", {}).items():
        snap = live_snapshots.get(code)
        lv = state["levels"].get(code)
        if not snap or not lv or lv.get("lite"):
            continue
        c, o, h, l = snap["c"], snap["o"], snap["h"], snap["l"]
        chg, chg_5d, clv = snap["chg"], snap["chg_5d"], snap["clv"]
        if chg <= -5.0:
            continue
        idx_close_chg = ctx["idx_chg_by_mkt"].get(info["market"]) if idx_valid else None

        valid_sigs = []
        for sig_id, sig_meta in info["signals"].items():
            ok = False
            recalc = dict(sig_meta)
            if sig_id == "NEW_1":
                pl = lv["sweep_pl"]
                ok = (pl > 0 and pl * 0.97 <= l < pl and c >= pl * 1.005 and c > o and clv >= 0.6)
                recalc["stop"] = l
                raw_t1 = snap["ma20"] if snap["ma20"] > c * 1.03 else max(snap["hh20"], lv["hh60"])
                recalc["target"] = max(raw_t1, c * 1.08)
                recalc["buy_zone"] = f"{int(pl):,}~{int(c):,}원"
            elif sig_id == "NEW_2":
                r_line = max(snap["ma60"], snap["ma120"])
                ok = (c > r_line * 1.01)
                stop_p = _calc_breakout_stop(c, r_line)
                recalc["stop"] = stop_p
                recalc["target"] = _calc_breakout_target(c, stop_p, lv["hh120"], lv["hh240"])
                recalc["buy_zone"] = f"{int(r_line):,}~{int(c):,}원"
                recalc["breakout_line"] = r_line
            elif sig_id == "NEW_3":
                top_c = lv["ichimoku_top"]
                t_val = (max(lv["hh8"], h) + min(lv["ll8"], l)) / 2.0
                k_val = (max(lv["hh25"], h) + min(lv["ll25"], l)) / 2.0
                ok = (top_c > 0 and c > top_c * 1.01 and t_val >= k_val and c > lv["c_25_ago"])
                stop_p = _calc_breakout_stop(c, top_c)
                recalc["stop"] = stop_p
                recalc["target"] = _calc_breakout_target(c, stop_p, lv["hh120"], lv["hh240"])
                recalc["buy_zone"] = f"{int(top_c):,}~{int(c):,}원"
                recalc["breakout_line"] = top_c
            elif sig_id == "NEW_4":
                ok = (c >= snap["ma20"] * 0.985 and chg > -5.0 and snap["rvol"] <= 120.0)
                recalc["stop"] = snap["ma20"] * 0.97
                recalc["target"] = snap["hh20"]
                recalc["buy_zone"] = f"{int(snap['ma20'] * 0.99):,}~{int(snap['ma20'] * 1.01):,}원"
            elif sig_id == "NEW_5":
                cb = lv.get("candle_b")
                ok = (cb is not None and c >= cb["mid"] * 0.99)
                if cb:
                    recalc["stop"] = cb["open"]
                    recalc["target"] = cb["high"]
                    recalc["buy_zone"] = f"{int(cb['mid']):,}~{int(cb['mid'] * 1.02):,}원"
            elif sig_id == "NEW_6":
                ok = (idx_close_chg is not None and idx_close_chg <= -1.0 and chg >= 2.0 and c > o and clv >= 0.6)
                recalc["stop"] = l
                recalc["target"] = h * 1.08
                recalc["buy_zone"] = f"{int(h):,}원 돌파 시"
            elif sig_id == "NEW_7":
                if not idx_valid:
                    continue
                ok = (
                    snap["rs_today"] > lv["max_rs_120"]
                    and c < lv["hh120"]
                    and c > o
                    and chg > 0.0
                    and clv >= 0.5
                    and c > snap["ma60"]
                )
                recalc["stop"] = snap["ma20"]
                recalc["target"] = lv["hh120"]
                recalc["buy_zone"] = f"20일선({int(snap['ma20']):,}원) 눌림 or {int(lv['hh120']):,}원 돌파"
            if ok:
                valid_sigs.append((sig_id, recalc))

        if not valid_sigs:
            continue

        ids = {s for s, _ in valid_sigs}
        if {"NEW_2", "NEW_3"} <= ids:
            line = min(m["breakout_line"] for s, m in valid_sigs if s in ("NEW_2", "NEW_3"))
            sp = _calc_breakout_stop(c, line)
            tp = _calc_breakout_target(c, sp, lv["hh120"], lv["hh240"])
            for s, m in valid_sigs:
                if s in ("NEW_2", "NEW_3"):
                    m["stop"], m["target"], m["breakout_line"] = sp, tp, line

        closing_validated_map[code] = {sid: meta for sid, meta in valid_sigs}

        valid_sigs.sort(key=lambda x: base_scores.get(x[0], 0), reverse=True)
        _, top_meta = valid_sigs[0]
        stop_p, target_p = top_meta["stop"], top_meta["target"]
        rr = ((target_p - c) / (c - stop_p)) if (c > stop_p and target_p > c) else 0.0
        if rr < 1.0:
            continue

        score = max(base_scores.get(s[0], 0) for s in valid_sigs)
        if len(valid_sigs) >= 2:
            score += 15
        if clv >= 0.8:
            score += 10
        elif clv < 0.4:
            score -= 15
        adv_mult = (snap["amt"] / lv["adv20"]) if lv["adv20"] > 0 else 0.0
        if adv_mult >= 3.0:
            score += 10
        elif adv_mult >= 2.0:
            score += 5
        if rr >= 2.0:
            score += 10
        if chg >= 12.0 or chg_5d >= 25.0:
            score -= 15
        b_line = _fnum(top_meta.get("breakout_line"))
        if b_line > 0 and ((c / b_line) - 1.0) * 100.0 > 10.0:
            score -= 10

        scored_list.append({
            "code": code, "name": info["name"], "market": info["market"], "score": score,
            "labels": " + ".join(s[1]["label"] for s in valid_sigs),
            "c": c, "chg": chg, "adv_mult": adv_mult,
            "buy_zone": top_meta["buy_zone"], "stop": stop_p, "target": target_p, "rr": rr,
        })

    sync_closing_csv_targets(state["date"], closing_validated_map, live_snapshots)

    setups = state.get("active_setups", {})
    for key, st in list(setups.items()):
        if st.get("created_date") != state["date"]:
            continue
        s_code, s_id = st["code"], st["sig_id"]
        if s_id in ("NEW_6", "NEW_7") and not idx_valid:
            continue
        snap = live_snapshots.get(s_code)
        survived = s_code in closing_validated_map and s_id in closing_validated_map[s_code]
        if not survived or not snap:
            setups.pop(key, None)
        else:
            meta = closing_validated_map[s_code][s_id]
            st["setup_high"] = float(snap["h"])
            st["setup_low"] = float(snap["l"])
            st["stop_price"] = float(meta["stop"])
            st["target_price"] = float(meta["target"])

    hl = state.get("health", {})
    idx_stat = "실시간정상" if idx_valid else "일부지연"
    health_line = (
        f"🩺 **시스템 헬스체크:** 스캔 `{hl.get('target_cnt', CONFIG['TOP_N'] * 2)}종목` | "
        f"기준선 `{hl.get('levels_ok', len(state['levels']))}건` (신규상장 라이트 `{hl.get('lite_cnt', 0)}`) | "
        f"시세 커버리지 `{ctx['quote_coverage']:.0%}` | 지수 `{idx_stat}`"
    )
    if hl.get("corp_action_cnt"):
        health_line += f" | 수정주가 재계산 `{hl['corp_action_cnt']}`"

    weekly_due, weekly_key = _weekly_summary_due(state)
    weekly_summary = build_weekly_performance_summary() if weekly_due else ""
    footer_block = f"\n\n{health_line}" + (f"\n\n{weekly_summary}" if weekly_summary else "")

    if not scored_list:
        sent_ok = send_discord_embed(
            ctx["webhook_url"],
            title=f"📋 [{state['date']} 장 마감 브리핑]",
            description=(
                "📖 **알림 의미:** 장중 발생한 시그널을 정규장 확정 종가 기준으로 재검증한 결과, 내일 시초가 공략 기준(손익비 1:1 이상)을 통과한 종목이 없습니다.\n\n"
                "🧭 **행동 지침:** 무리한 신규 진입 없이 현금을 보유하며 다음 거래일 장중 시그널을 대기하세요."
                + footer_block
            ),
            color=9807270,
            mention=False,
        )
    else:
        top3 = sorted(scored_list, key=lambda x: x["score"], reverse=True)[:3]
        lines = []
        for rank, item in enumerate(top3, 1):
            m_badge = "🔵" if item["market"] == "KOSPI" else "🟠"
            lines.append(
                f"**{rank}위. {m_badge} {item['name']} ({item['code']})** — 종합 **{item['score']}점**\n"
                f"• 시그널: `{item['labels']}`\n"
                f"• 종가/등락/거래배율: **{int(item['c']):,}원** (`{item['chg']:+.2f}%`) · 평상시 대비 `{item['adv_mult']:.1f}배`\n"
                f"• 내일 매수구간: `{item['buy_zone']}` | 손절 `{int(item['stop']):,}원` | 1차목표 `{int(item['target']):,}원` (손익비 `1:{item['rr']:.1f}`)"
            )
        sent_ok = send_discord_embed(
            ctx["webhook_url"],
            title=f"🏆 [{state['date']} 장 마감 브리핑 TOP {len(top3)}]",
            description=(
                "📖 **알림 의미:** 당일 포착 시그널을 정규장 확정 종가 기준으로 재검증·재계산하여 선별한 내일 시초가 최우선 관심종목입니다.\n\n"
                + "\n\n".join(lines)
                + footer_block
            ),
            color=15844367,
            fields=[{
                "name": "🧭 내일(익일) 시초가 대응 가이드",
                "value": (
                    "• **+3% 이상 갭상승 출발 시:** 절대 시초가 추격 금지 — 제시된 매수구간까지 눌림 대기\n"
                    "• **매수구간 안에서 출발 시:** 시가 지지를 확인한 뒤 1차 분할 진입\n"
                    "• **손절가 아래에서 출발 시:** 해당 종목 시나리오 즉시 폐기(패스)"
                ),
                "inline": False,
            }],
            mention=True,
        )
    if not sent_ok:
        return 0
    commit_once(state, "MARKET", "BATCH_8_CLOSING")
    if weekly_summary:
        state["weekly_sent_week"] = weekly_key
    _checkpoint(state)
    return 1


# ======================================================================
# 메인
# ======================================================================
def main():
    webhook_url = os.getenv("DISCORD_WEBHOOK_URL", "").strip().strip('"').strip("'")
    if not webhook_url:
        raise ValueError("DISCORD_WEBHOOK_URL 시크릿이 설정되지 않았습니다.")
    if not webhook_url.startswith("https://"):
        raise ValueError("DISCORD_WEBHOOK_URL 형식이 올바르지 않습니다 (https://로 시작해야 함).")

    run_dt = now_kst()
    today = run_dt.strftime("%Y-%m-%d")
    run_hhmm = run_dt.hour * 100 + run_dt.minute
    sched = get_session_schedule(today)
    if run_hhmm < sched["start_check"]:
        print(f"{sched['start_check']} 이전(개장 전 및 초기 체결 안정화 대기 구간)이므로 종료합니다.")
        return

    state = load_state(today)
    if not check_trading_day_and_index_history(state, sched):
        return

    ctx = None
    try:
        universe_df = build_universe(state)
        ensure_daily_levels(state, universe_df)
        _checkpoint(state)

        df, idx_valid, idx_live_map, idx_chg_map, quote_dt, coverage = sync_live_quotes(state, universe_df)
        hhmm = quote_dt.hour * 100 + quote_dt.minute
        is_intraday = hhmm < sched["closing_check"]
        empirical_curve = _load_empirical_volume_curve() if sched["total_min"] == 390.0 else None
        elapsed_ratio = get_market_elapsed_ratio(sched, quote_dt, empirical_curve)
        print(f"시세 시각 {quote_dt.strftime('%H:%M:%S')} | 장중={is_intraday} | 거래량 진행률 {elapsed_ratio:.3f} ({'실측곡선' if empirical_curve else '기본곡선'})")

        ctx = {
            "state": state,
            "webhook_url": webhook_url,
            "sched": sched,
            "hhmm": hhmm,
            "quote_dt": quote_dt,
            "quote_coverage": coverage,
            "is_intraday": is_intraday,
            "is_after_1h": hhmm >= sched["after_1h"],
            "collect_batch": hhmm < sched["catchup_end"],
            "idx_valid": idx_valid,
            "idx_chg_by_mkt": {"KOSPI": idx_chg_map.get("KS11"), "KOSDAQ": idx_chg_map.get("KQ11")},
            "idx_live_by_mkt": {"KOSPI": idx_live_map.get("KS11", 0.0), "KOSDAQ": idx_live_map.get("KQ11", 0.0)},
            "elapsed_ratio": elapsed_ratio,
            "buffer_mult": 1.0 + (CONFIG["LOW_TOUCH_BUFFER_PCT"] / 100.0),
            "base_prices": state.get("base_prices", {}),
            "live_snapshots": {},
            "basic_alerts": [],
            "batch_6": [],
            "batch_7": [],
            "basis_mismatch": [],
            "sent_count": 0,
            "curve_v": 0.0,
            "curve_b": 0.0,
            "curve_n": 0,
            "errors": 0,
        }

        for _, row in df.iterrows():
            try:
                _process_stock(ctx, row)
            except Exception as e:
                ctx["errors"] += 1
                if ctx["errors"] <= 3:
                    print(f"종목 처리 오류({row.get('Code')}): {type(e).__name__}: {e}")
                    traceback.print_exc()
        if ctx["errors"]:
            print(f"경고: 종목 처리 오류 {ctx['errors']}건 (해당 종목만 건너뜀)")
        if ctx["basis_mismatch"]:
            print(f"수정주가/가격기준 불일치 감지 → fchart 재계산 예약: {ctx['basis_mismatch'][:5]}")

        top_codes = set(df.loc[df["InTop200"].astype(bool), "Code"])
        curve_den = sum(1 for cd in top_codes if state["levels"].get(cd) and not state["levels"][cd].get("lite"))
        curve_cov = (ctx["curve_n"] / curve_den) if curve_den else 0.0
        curve_ok = sched["is_regular"] and ctx["curve_v"] > 0 and curve_cov >= CONFIG["MIN_CURVE_COVERAGE"]
        if curve_ok and is_intraday and hhmm < sched["close_hhmm"]:
            state["volume_curve_log"][f"{hhmm:04d}"] = {"v": round(ctx["curve_v"], 0), "b": round(ctx["curve_b"], 2), "n": ctx["curve_n"]}

        if is_intraday and ctx["basic_alerts"]:
            ctx["sent_count"] += flush_basic_alerts(webhook_url, state, ctx["basic_alerts"])

        closing_ready = (not is_intraday) and coverage >= CONFIG["MIN_QUOTE_COVERAGE"]
        if is_intraday:
            ctx["sent_count"] += evaluate_follow_up_setups(ctx, closing_mode=False)
        elif closing_ready:
            ctx["sent_count"] += evaluate_follow_up_setups(ctx, closing_mode=True)

        slot_6 = None
        if hhmm_add(sched["open_hhmm"], 120) <= hhmm < hhmm_add(sched["open_hhmm"], 240):
            slot_6 = "BATCH_6_MORNING"
        elif hhmm_add(sched["close_hhmm"], -70) <= hhmm < sched["catchup_end"]:
            slot_6 = "BATCH_6_AFTERNOON"
        if slot_6 and (is_intraday or closing_ready):
            ctx["sent_count"] += send_batch_6(ctx, slot_6)
        if hhmm_add(sched["close_hhmm"], -40) <= hhmm < sched["catchup_end"] and (is_intraday or closing_ready):
            ctx["sent_count"] += send_batch_7(ctx)

        if not is_intraday:
            if not closing_ready:
                print(f"경고: 시세 커버리지 {coverage:.1%} < {CONFIG['MIN_QUOTE_COVERAGE']:.0%} → 마감 브리핑·성과 집계를 다음 실행으로 이월합니다.")
            else:
                if can_fire_once(state, "MARKET", "CSV_CLOSE_DONE"):
                    if update_signal_csv_performance(state, ctx["live_snapshots"]):
                        commit_once(state, "MARKET", "CSV_CLOSE_DONE")
                if can_fire_once(state, "MARKET", "VOL_CURVE_SAVED") and curve_ok:
                    if save_daily_volume_curve(state["date"], state["volume_curve_log"], ctx["curve_v"], ctx["curve_b"]):
                        commit_once(state, "MARKET", "VOL_CURVE_SAVED")
                ctx["sent_count"] += send_closing_briefing(ctx)
    finally:
        save_state(state)

    print(f"스캔 완료 (발송 알림: {ctx['sent_count'] if ctx else 0}건)")


if __name__ == "__main__":
    main()
