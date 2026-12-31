"""
data/courses.json 의 모든 코스(entry·exit 좌표)와 주요 도시 21곳(시청 좌표, CITIES)에 대해
기상청 단기예보(getVilageFcst)를 받아 오늘~3일 뒤 날씨 요약을 data/weather.json 으로 생성한다.

- 좌표 → 기상청 격자(nx, ny) LCC(DFS) 변환, 격자당 1번만 호출(실패 시 최대 3회 시도).
  도시 격자가 코스 격자와 같으면 그 격자는 한 번만 호출한다.
- 순차 요청 1개(MAX_WORKERS=1). 요청 간격 0.2초는 전역 rate limiter + Lock 기준으로 지킨다.
- 요청 순서: data/weather.json 기존 값만 보고 '오래된순'으로 격자를 정렬한다
  (기존 값이 없거나 오늘 이후 날짜가 없는 격자 → 그다음 오래된 예보 날짜 순, 빠진 날짜 많은 순).
  같은 오래됨이면 도시 21곳(CITIES) 격자를 코스 격자보다 먼저 둔다(홈 날씨 카드가 도시 기준).
  기존 값의 날짜만 쓰므로 weather.json 스키마는 그대로다.
- 시간 예산 20분: 스크립트 시작(time.monotonic()) 후 TIME_BUDGET 초가 지나면 새 격자 요청을 중단하고 받은 데까지 저장한다.
  못 받은 코스·도시는 기존 data/weather.json 의 값을 그대로 유지하되, 오늘(KST) 이전 날짜는 제거한다.
- 첫 바퀴에서 실패한 격자는 끝에 한 번 더 재시도한다(시간 예산 안에서만).
- 요청 순서상 처음 격자 5곳이 연달아 실패하면(아직 하나도 못 받은 상태) 기상청 장애로 보고 즉시 중단(OutageError).
  도시 격자가 앞에 오므로 처음 5곳이 도시 격자인 경우가 많다.
- 코스의 두 격자(entry/exit)는 '더 나쁜 쪽' 기준으로 합친다.
- 도시는 격자 하나라 보정 없이 summarize_grid_day 결과를 그대로 쓴다.
- 예보가 없는 날은 빼고, 날씨를 하나도 못 받은 코스·도시는 기존 값이 있으면 유지한다.
- 출력: generatedAt, base(이번에 받은 격자 기준), source, courses, cities(도시별 name·lat·lon·days).
- 전체 실패(키 오류·모든 격자 실패 등)나 이번에 받은 코스가 0이면 기존 data/weather.json 을 그대로 두고 종료코드 1.
- generatedAt 을 뺀 내용이 이전과 같으면 파일을 덮어쓰지 않고 종료.
- 키는 환경변수 KMA_SERVICE_KEY(공공데이터포털 Decoding 키). 로그/예외에 키나 키가 든 URL 을 남기지 않는다.
- 표준 라이브러리만 사용.
"""
import json
import math
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COURSES = ROOT / "data" / "courses.json"
OUT = ROOT / "data" / "weather.json"

KST = timezone(timedelta(hours=9))
API_URL = "http://apis.data.go.kr/1360000/VilageFcstInfoService_2.0/getVilageFcst"
ISSUE_HOURS = (2, 5, 8, 11, 14, 17, 20, 23)  # 매 3시간 발표
FORECAST_DAYS = 4  # 오늘 포함 4일(오늘~+3일)
SLEEP_BETWEEN = 0.2
MAX_TRIES = 3  # 실패 시 재시도 포함 최대 시도 횟수
TIMEOUT = 20
OUTAGE_GRIDS = 5  # 처음부터 연달아 이만큼 격자가 실패하면 기상청 장애로 보고 바로 중단
TIME_BUDGET = 20 * 60  # 스크립트 시작 후 이 초가 지나면 새 격자 요청을 중단하고 받은 데까지 저장
MAX_WORKERS = 1  # 동시 요청 수 — 1 = 순차 실행 (요청 간격 0.2초는 전역 기준으로 유지)
MIN_CALL_BUDGET = 1.0  # 남은 시간이 이보다 적으면 새 호출을 하지 않는다
SOURCE = "기상청 단기예보"

# 시간 예산의 기준점 — 스크립트 시작 시점
START_TIME = time.monotonic()

# 주요 도시 21곳 — 앱 '출발 도우미'용. 시청 위치 좌표(위도, 경도).
# 출처: OpenStreetMap(Nominatim/Overpass, ODbL) 시청 건물·노드 좌표를 소수 4자리로 반올림.
# (카카오 좌표 사용 안 함)
CITIES = [
    ("seoul", "서울", 37.5668, 126.9784),        # 서울특별시청 (way 198561926)
    ("incheon", "인천", 37.4561, 126.7052),      # 인천광역시청 (way 238024537)
    ("suwon", "수원", 37.2634, 127.0287),        # 수원시청 (node 1912558058)
    ("chuncheon", "춘천", 37.8814, 127.7302),     # 춘천시청 (way 824134523)
    ("wonju", "원주", 37.3420, 127.9196),        # 원주시청 (node 358015312)
    ("gangneung", "강릉", 37.7519, 128.8759),    # 강릉시청 (node 11687596361)
    ("cheongju", "청주", 36.6425, 127.4890),     # 청주시청 (node 282684005)
    ("cheonan", "천안", 36.8151, 127.1140),      # 천안시청 (relation 18451371)
    ("daejeon", "대전", 36.3504, 127.3847),      # 대전광역시청 (node 1904388026)
    ("jeonju", "전주", 35.8241, 127.1482),       # 전주시청 (relation 13178301)
    ("gwangju", "광주", 35.1601, 126.8515),      # 광주광역시청 청사 (way 1194677087)
    ("mokpo", "목포", 34.8115, 126.3918),        # 목포시청 (way 502036385)
    ("yeosu", "여수", 34.7605, 127.6623),        # 여수시청 본청 (way 1347908410)
    ("daegu", "대구", 35.8715, 128.6019),        # 대구광역시청 (node 1903901577)
    ("andong", "안동", 36.5684, 128.7296),       # 안동시청 (way 547432915)
    ("pohang", "포항", 36.0190, 129.3432),       # 포항시청 (way 469052482)
    ("busan", "부산", 35.1799, 129.0752),        # 부산광역시청 (way 468977727)
    ("ulsan", "울산", 35.5395, 129.3114),        # 울산광역시청 (node 1904481137)
    ("changwon", "창원", 35.2279, 128.6818),     # 창원시청 (node 1904506976)
    ("jinju", "진주", 35.1802, 128.1077),        # 진주시청 (way 452718125)
    ("jeju", "제주", 33.4998, 126.5313),         # 제주시청 (relation 18504190)
]

# 인증 키 자체 오류 — 재시도·이전 발표 시각 시도 없이 바로 중단
AUTH_ERROR_CODES = {"20", "21", "30", "31", "32", "33"}
AUTH_ERROR_MARKERS = (
    "SERVICE_KEY",
    "ACCESS_DENIED",
    "DEADLINE",
    "UNREGISTERED_IP",
    "UNSIGNED_CALL",
)

SKY_LABEL = {"1": "맑음", "2": "구름많음", "3": "구름많음", "4": "흐림"}
SKY_RANK = {"맑음": 0, "구름많음": 1, "흐림": 2}
PTY_LABEL = {
    "1": "비",
    "2": "비/눈",
    "3": "눈",
    "4": "소나기",
    "5": "빗방울",
    "6": "빗방울눈날림",
    "7": "눈날림",
}
PTY_RANK = {
    "소나기": 1,
    "빗방울": 1,
    "비": 2,
    "빗방울눈날림": 2,
    "눈날림": 2,
    "비/눈": 3,
    "눈": 3,
}

SERVICE_KEY = os.environ.get("KMA_SERVICE_KEY", "").strip()

# 실행 중 채워지는 상태 (스레드 공용 — 반드시 락으로 보호)
call_count = 0
_state_lock = threading.Lock()
_log_lock = threading.Lock()
_stop_event = threading.Event()  # 인증 오류·장애로 인한 즉시 중단
_auth_error: "AuthError | None" = None
_outage_error: "OutageError | None" = None
_budget_hit = False
_next_slot_at = 0.0  # 전역 0.2초 간격 예약 시각


class AuthError(Exception):
    """인증 키 자체 오류(resultCode/resultMsg)."""

    def __init__(self, code: str, msg: str):
        super().__init__(f"resultCode={code}, resultMsg={msg}")
        self.code = code
        self.msg = msg


class OutageError(Exception):
    """기상청 서버 장애로 보이는 경우(처음 격자들이 연달아 실패)."""


class FetchError(Exception):
    """일시적 호출 실패(네트워크, HTTP 5xx 등)."""


class BudgetExceeded(Exception):
    """20분 시간 예산을 넘겨 새 호출을 하지 않음."""


class StopFetching(Exception):
    """다른 요청에서 인증 오류·장애가 확인돼 더 이상 격자를 받지 않음."""


def log(msg: str) -> None:
    with _log_lock:
        print(msg, flush=True)


def _remaining() -> float:
    """시간 예산에 남은 초."""
    return TIME_BUDGET - (time.monotonic() - START_TIME)


def _reset_run_state() -> None:
    """한 번의 빌드에 쓸 공용 상태를 초기화한다."""
    global call_count, _auth_error, _outage_error, _budget_hit, _next_slot_at
    with _state_lock:
        call_count = 0
        _auth_error = None
        _outage_error = None
        _budget_hit = False
        _next_slot_at = time.monotonic()
    _stop_event.clear()


def mask(text: object) -> str:
    """로그에 키가 새지 않도록 마스킹."""
    s = str(text)
    if SERVICE_KEY:
        s = s.replace(SERVICE_KEY, "***")
        s = s.replace(urllib.parse.quote(SERVICE_KEY, safe=""), "***")
    s = re.sub(r"(serviceKey=)[^&\s'\"<>]+", r"\1***", s)
    return s


# ---------------- 좌표 → 격자 (기상청 LCC DFS) ----------------

def latlon_to_grid(lat: float, lon: float) -> tuple[int, int]:
    """기상청 단기예보 격자 좌표(nx, ny). 서울시청 (37.5665, 126.9780) → (60, 127)."""
    RE = 6371.00877
    GRID = 5.0
    SLAT1 = 30.0
    SLAT2 = 60.0
    OLON = 126.0
    OLAT = 38.0
    XO = 43
    YO = 136
    DEGRAD = math.pi / 180.0

    re_grid = RE / GRID
    slat1 = SLAT1 * DEGRAD
    slat2 = SLAT2 * DEGRAD
    olon = OLON * DEGRAD
    olat = OLAT * DEGRAD

    sn = math.tan(math.pi * 0.25 + slat2 * 0.5) / math.tan(math.pi * 0.25 + slat1 * 0.5)
    sn = math.log(math.cos(slat1) / math.cos(slat2)) / math.log(sn)
    sf = math.tan(math.pi * 0.25 + slat1 * 0.5)
    sf = math.pow(sf, sn) * math.cos(slat1) / sn
    ro = math.tan(math.pi * 0.25 + olat * 0.5)
    ro = re_grid * sf / math.pow(ro, sn)

    ra = math.tan(math.pi * 0.25 + lat * DEGRAD * 0.5)
    ra = re_grid * sf / math.pow(ra, sn)
    theta = lon * DEGRAD - olon
    if theta > math.pi:
        theta -= 2.0 * math.pi
    if theta < -math.pi:
        theta += 2.0 * math.pi
    theta *= sn

    x = math.floor(ra * math.sin(theta) + XO + 0.5)
    y = math.floor(ro - ra * math.cos(theta) + YO + 0.5)
    return int(x), int(y)


# ---------------- 발표 시각 ----------------

def base_times(now: datetime) -> tuple[datetime, datetime]:
    """
    (가장 최근 발표 시각, 그 이전 발표 시각) — KST.
    '지금보다 10분 이상 지난' 발표 시각 중 가장 최근 것.
    예: 00:05 → 전날 2300, 02:10 → 당일 0200.
    """
    now = now.astimezone(KST)
    cutoff = now - timedelta(minutes=10)
    candidates = []
    for shift in (0, -1, -2):
        d = (cutoff + timedelta(days=shift)).date()
        for h in ISSUE_HOURS:
            candidates.append(datetime(d.year, d.month, d.day, h, 0, tzinfo=KST))
    eligible = [c for c in candidates if c <= cutoff]
    latest = max(eligible)
    return latest, latest - timedelta(hours=3)


# ---------------- API 호출 ----------------

def _parse_response(raw: str) -> tuple[str, str, list[dict]]:
    """(resultCode, resultMsg, items). JSON·XML 오류 응답 모두 처리."""
    try:
        data = json.loads(raw)
    except Exception:  # noqa: BLE001
        data = None
    if isinstance(data, dict) and "response" in data:
        resp = data.get("response") or {}
        header = resp.get("header") or {}
        code = str(header.get("resultCode", "")).strip()
        msg = str(header.get("resultMsg", "")).strip()
        body = resp.get("body") or {}
        items = (body.get("items") or {}).get("item") or []
        if isinstance(items, dict):
            items = [items]
        if not isinstance(items, list):
            items = []
        return code, msg, items

    code = ""
    msg = ""
    m = re.search(r"<returnReasonCode>\s*([^<]+?)\s*</returnReasonCode>", raw)
    if m:
        code = m.group(1).strip()
    m = re.search(r"<returnAuthMsg>\s*([^<]+?)\s*</returnAuthMsg>", raw)
    if m:
        msg = m.group(1).strip()
    if not msg:
        m = re.search(r"<resultMsg>\s*([^<]+?)\s*</resultMsg>", raw)
        if m:
            msg = m.group(1).strip()
    if not code:
        m = re.search(r"<resultCode>\s*([^<]+?)\s*</resultCode>", raw)
        if m:
            code = m.group(1).strip()
    return code, msg, []


def _is_auth_error(code: str, msg: str) -> bool:
    if code in AUTH_ERROR_CODES:
        return True
    up = (msg or "").upper()
    return any(marker in up for marker in AUTH_ERROR_MARKERS)


def _reserve_rate_slot() -> float:
    """전역 0.2초 간격: 이 요청이 시작될 수 있는 시각을 예약하고 대기할 초를 반환한다."""
    global _next_slot_at
    with _state_lock:
        now = time.monotonic()
        slot = max(now, _next_slot_at)
        _next_slot_at = slot + SLEEP_BETWEEN
    return slot - now


def _call_api(nx: int, ny: int, base: datetime) -> tuple[str, str, list[dict]]:
    global call_count
    if _stop_event.is_set():
        raise StopFetching()
    remaining = _remaining()
    if remaining < MIN_CALL_BUDGET:
        raise BudgetExceeded()
    wait = _reserve_rate_slot()
    if wait > 0:
        if wait > remaining - MIN_CALL_BUDGET:
            raise BudgetExceeded()
        time.sleep(wait)
    if _stop_event.is_set():
        raise StopFetching()
    remaining = _remaining()
    if remaining < MIN_CALL_BUDGET:
        raise BudgetExceeded()
    timeout = min(TIMEOUT, remaining)
    params = {
        "serviceKey": SERVICE_KEY,
        "dataType": "JSON",
        "pageNo": "1",
        "numOfRows": "1500",
        "base_date": base.strftime("%Y%m%d"),
        "base_time": base.strftime("%H%M"),
        "nx": str(nx),
        "ny": str(ny),
    }
    url = API_URL + "?" + urllib.parse.urlencode(params, safe="")
    req = urllib.request.Request(url, headers={"Accept": "application/json"})
    with _state_lock:
        call_count += 1
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as e:
        body = ""
        try:
            body = e.read().decode("utf-8", errors="replace")
        except Exception:  # noqa: BLE001
            pass
        code, msg, _ = _parse_response(body)
        if _is_auth_error(code, msg) or e.code in (401, 403):
            if _is_auth_error(code, msg) or not code:
                raise AuthError(code or str(e.code), msg or f"HTTP {e.code}")
        raise FetchError(f"HTTP {e.code} (resultCode={code}, resultMsg={msg})")
    except Exception as e:  # noqa: BLE001
        # URL 이 들어갈 수 있는 예외 메시지는 마스킹해서 남긴다
        raise FetchError(f"{type(e).__name__}: {mask(e)}")
    code, msg, items = _parse_response(raw)
    return code, msg, items


def fetch_grid(nx: int, ny: int, bases: tuple[datetime, datetime]) -> tuple[list[dict] | None, datetime | None]:
    """
    한 격자의 예보를 받는다. 최신 발표 시각 → (데이터 없음/오류) 이전 발표 시각 한 번 더.
    일시 오류는 최대 3회 시도. 인증 키 오류면 AuthError, 시간 예산 소진은 BudgetExceeded,
    다른 요청의 중단(인증 오류·장애)은 StopFetching 을 올린다.
    """
    latest, prev = bases
    for base in (latest, prev):
        transient = 0
        while transient < MAX_TRIES:
            try:
                code, msg, items = _call_api(nx, ny, base)
            except AuthError:
                raise
            except (BudgetExceeded, StopFetching):
                raise
            except FetchError as e:
                transient += 1
                log(f"  ! 격자 ({nx},{ny}) {base:%Y%m%d %H%M} 호출 실패 {transient}/{MAX_TRIES}: {mask(e)}")
                if _stop_event.is_set():
                    raise StopFetching()
                continue
            if code == "00" and items:
                return items, base
            if _is_auth_error(code, msg):
                raise AuthError(code, msg)
            # NO_DATA(03)·빈 결과 등 → 이전 발표 시각으로 한 번 더
            log(
                f"  · 격자 ({nx},{ny}) {base:%Y%m%d %H%M} 예보 없음/오류 "
                f"(resultCode={code}, resultMsg={msg}) — 이전 발표 시각으로 재시도"
            )
            break
        else:
            # 일시 오류 3회 시도 모두 실패
            return None, None
    return None, None


def _run_batch(grids: list[tuple[int, int]], bases: tuple[datetime, datetime], first_pass: bool) -> list:
    """
    격자 목록을 MAX_WORKERS 스레드로 받는다.
    outcomes[i]: ("ok", items, used) | ("fail",) | ("skipped",) | ("stopped",) | None(미시도)
    첫 바퀴(first_pass)에서는 앞 격자부터 결과를 따져 성공이 나오기 전에 OUTAGE_GRIDS 곳이 연달아 실패하면
    장애로 보고 중단한다(기존 순차 로직과 같은 판정).
    """
    global _auth_error, _outage_error, _budget_hit
    n = len(grids)
    outcomes: list = [None] * n
    next_idx = 0
    idx_lock = threading.Lock()
    progress_lock = threading.Lock()
    resolved: dict[int, bool] = {}  # 인덱스 → 성공 여부 (첫 바퀴 장애 판정용)
    prefix = 0  # 아직 결과가 안 나온 첫 격자 위치
    prefix_broken = False  # 앞쪽에서 성공이 하나 나왔는지 = "처음부터 연달아 실패" 아님
    prefix_fails = 0

    def record(i: int, outcome: tuple, ok: bool) -> None:
        global _outage_error
        nonlocal prefix, prefix_broken, prefix_fails
        outcomes[i] = outcome
        if not first_pass:
            return
        with progress_lock:
            resolved[i] = ok
            if prefix_broken:
                return
            # 순서대로 격자 0,1,2... 를 보며 결과가 나온 대로 따져, 성공이 먼저 나오기 전에
            # 앞에서부터 OUTAGE_GRIDS 곳이 연달아 실패하면 장애로 본다(기존 순차 로직과 동일한 판정).
            while prefix < n and prefix in resolved:
                if resolved[prefix]:
                    prefix_broken = True
                    return
                prefix += 1
                prefix_fails += 1
                if prefix_fails >= OUTAGE_GRIDS:
                    _outage_error = OutageError(f"처음 격자 {prefix_fails}곳 연속 실패")
                    _stop_event.set()
                    return

    def worker() -> None:
        global _auth_error, _budget_hit
        nonlocal next_idx
        while True:
            if _stop_event.is_set():
                return
            if _remaining() < MIN_CALL_BUDGET:
                with progress_lock:
                    _budget_hit = True
                return
            with idx_lock:
                i = next_idx
                if i >= n:
                    return
                next_idx += 1
            g = grids[i]
            try:
                items, used = fetch_grid(g[0], g[1], bases)
            except AuthError as e:
                with _state_lock:
                    if _auth_error is None:
                        _auth_error = e
                _stop_event.set()
                outcomes[i] = ("stopped",)
                return
            except BudgetExceeded:
                with progress_lock:
                    _budget_hit = True
                outcomes[i] = ("skipped",)
                return
            except StopFetching:
                outcomes[i] = ("stopped",)
                return
            except Exception as e:  # noqa: BLE001
                # 한 격자의 예상 못한 오류가 전체 실행을 죽이지 않게 그 격자만 실패로 센다
                log(f"  ! 격자 ({g[0]},{g[1]}) 처리 오류: {type(e).__name__}: {mask(e)}")
                record(i, ("fail",), False)
                continue
            if items is None or used is None:
                record(i, ("fail",), False)
            else:
                log(f"  · 격자 ({g[0]},{g[1]}) {used:%Y%m%d %H%M}: 항목 {len(items)}개")
                record(i, ("ok", items, used), True)

    if n == 0:
        return outcomes
    with ThreadPoolExecutor(max_workers=MAX_WORKERS, thread_name_prefix="kma-grid") as ex:
        futures = [ex.submit(worker) for _ in range(min(MAX_WORKERS, n))]
        for fut in futures:
            fut.result()
    return outcomes


def fetch_all_grids(all_grids: list[tuple[int, int]], bases: tuple[datetime, datetime]) -> dict:
    """
    1차로 모든 격자를 받고, 첫 바퀴에서 실패한 격자는 끝에 한 번 더 재시도한다(시간 예산 안에서만).
    인증 오류·장애(OutageError)는 그대로 올린다.
    """
    outcomes = _run_batch(all_grids, bases, first_pass=True)
    if _auth_error is not None:
        raise _auth_error
    if _outage_error is not None:
        raise _outage_error

    grid_items: dict[tuple[int, int], list[dict]] = {}
    grid_base: dict[tuple[int, int], datetime] = {}
    failed: list[tuple[int, int]] = []
    skipped: list[tuple[int, int]] = []
    for g, oc in zip(all_grids, outcomes):
        if oc is None:
            skipped.append(g)
        elif oc[0] == "ok":
            grid_items[g] = oc[1]
            grid_base[g] = oc[2]
        elif oc[0] == "fail":
            failed.append(g)
        else:  # skipped / stopped by budget
            skipped.append(g)

    retried = 0
    retry_ok = 0
    if failed and not _stop_event.is_set() and _remaining() >= MIN_CALL_BUDGET:
        retried = len(failed)
        log(f"실패 격자 {retried}개 재시도 시작 (남은 시간 {_remaining():.0f}초)")
        retry_outcomes = _run_batch(failed, bases, first_pass=False)
        if _auth_error is not None:
            raise _auth_error
        still_failed: list[tuple[int, int]] = []
        for g, oc in zip(failed, retry_outcomes):
            if oc is not None and oc[0] == "ok":
                grid_items[g] = oc[1]
                grid_base[g] = oc[2]
                retry_ok += 1
            else:  # 다시 실패 / 재시도도 예산으로 못 함
                still_failed.append(g)
        log(f"재시도 결과: {retried}개 중 {retry_ok}개 성공, {len(still_failed)}개 실패")
        failed = still_failed
    elif failed:
        log(f"실패 격자 {len(failed)}개 — 시간 예산 소진/중단으로 재시도하지 않음")

    return {
        "grid_items": grid_items,
        "grid_base": grid_base,
        "failed": failed,
        "skipped": skipped,
        "retried": retried,
        "retry_ok": retry_ok,
    }


# ---------------- 날씨 요약 ----------------

def _num(v: object) -> float | None:
    try:
        return float(str(v).strip())
    except (TypeError, ValueError):
        return None


def _hour(item: dict) -> int:
    t = str(item.get("fcstTime", "")).strip()
    try:
        return int(t) // 100
    except ValueError:
        return -1


def _has_snow(v: object) -> bool:
    """SNO 값에 실제 적설이 있는지. '적설없음', 0, 0.0cm 등은 아님."""
    s = str(v or "").strip()
    if not s or "적설없음" in s:
        return False
    m = re.search(r"-?\d+(?:\.\d+)?", s.replace(",", ""))
    if m:
        try:
            return float(m.group(0)) > 0
        except ValueError:
            return False
    return False


def _window_summary(day: list[dict], lo: int, hi: int) -> dict:
    """lo~hi시(포함) 구간의 하늘·강수·강수확률."""
    sub = [it for it in day if lo <= _hour(it) <= hi]
    skies = []
    pties = []
    pops = []
    for it in sub:
        cat = it.get("category")
        val = str(it.get("fcstValue", "")).strip()
        if cat == "SKY":
            label = SKY_LABEL.get(val)
            if label:
                skies.append(label)
        elif cat == "PTY":
            label = PTY_LABEL.get(val)
            if label:
                pties.append(label)
        elif cat == "POP":
            n = _num(val)
            if n is not None:
                pops.append(n)
    sky = max(skies, key=lambda s: SKY_RANK.get(s, 0)) if skies else None
    rain = max(pties, key=lambda p: PTY_RANK.get(p, 0)) if pties else None
    pop = int(round(max(pops))) if pops else 0
    return {"sky": sky, "rain": rain, "pop": pop}


def summarize_grid_day(items: list[dict], date_str: str) -> dict | None:
    """한 격자의 하루(YYYY-MM-DD) 요약. 예보가 없으면 None."""
    day = [it for it in items if str(it.get("fcstDate", "")).strip() == date_str.replace("-", "")]
    if not day:
        return None

    def values(cat: str) -> list[float]:
        out = []
        for it in day:
            if it.get("category") == cat:
                n = _num(it.get("fcstValue"))
                if n is not None:
                    out.append(n)
        return out

    tmp = values("TMP")
    tmn = values("TMN")
    tmx = values("TMX")
    if tmn:
        tmin = int(round(tmn[0]))
    elif tmp:
        tmin = int(round(min(tmp)))
    else:
        tmin = None
    if tmx:
        tmax = int(round(tmx[0]))
    elif tmp:
        tmax = int(round(max(tmp)))
    else:
        tmax = None

    am = _window_summary(day, 6, 11)   # 06~11시
    pm = _window_summary(day, 12, 17)  # 12~17시

    daytime = [it for it in day if 6 <= _hour(it) <= 18]  # 06~18시
    pops = [_num(it.get("fcstValue")) for it in daytime if it.get("category") == "POP"]
    pops = [p for p in pops if p is not None]
    winds = [_num(it.get("fcstValue")) for it in daytime if it.get("category") == "WSD"]
    winds = [w for w in winds if w is not None]
    pop_max = int(round(max(pops))) if pops else 0
    wind_max = round(max(winds), 1) if winds else 0.0

    snow = any(_has_snow(it.get("fcstValue")) for it in day if it.get("category") == "SNO")
    if not snow:
        snow = any(
            str(it.get("fcstValue", "")).strip() in ("2", "3")
            for it in day
            if it.get("category") == "PTY"
        )

    flags = []
    if pop_max >= 60:
        flags.append("rain")
    if wind_max >= 9:
        flags.append("wind")
    if tmin is not None and tmin <= 0:
        flags.append("ice")
    if snow:
        flags.append("snow")

    return {
        "date": date_str,
        "tmin": tmin,
        "tmax": tmax,
        "am": am,
        "pm": pm,
        "popMax": pop_max,
        "windMax": wind_max,
        "flags": flags,
    }


def _worst_sky(labels: list[str | None]) -> str | None:
    vals = [s for s in labels if s]
    return max(vals, key=lambda s: SKY_RANK.get(s, 0)) if vals else None


def _worst_rain(labels: list[str | None]) -> str | None:
    vals = [p for p in labels if p]
    return max(vals, key=lambda p: PTY_RANK.get(p, 0)) if vals else None


def merge_day_summaries(days: list[dict]) -> dict:
    """여러 격자의 같은 날 요약을 '더 나쁜 쪽' 기준으로 합친다."""
    tmins = [d["tmin"] for d in days if d.get("tmin") is not None]
    tmaxs = [d["tmax"] for d in days if d.get("tmax") is not None]
    tmin = min(tmins) if tmins else None
    tmax = max(tmaxs) if tmaxs else None
    pop_max = max(int(d.get("popMax") or 0) for d in days)
    wind_max = round(max(float(d.get("windMax") or 0.0) for d in days), 1)
    out = {
        "date": days[0]["date"],
        "tmin": tmin,
        "tmax": tmax,
        "am": {
            "sky": _worst_sky([d["am"].get("sky") for d in days]),
            "rain": _worst_rain([d["am"].get("rain") for d in days]),
            "pop": max(int(d["am"].get("pop") or 0) for d in days),
        },
        "pm": {
            "sky": _worst_sky([d["pm"].get("sky") for d in days]),
            "rain": _worst_rain([d["pm"].get("rain") for d in days]),
            "pop": max(int(d["pm"].get("pop") or 0) for d in days),
        },
        "popMax": pop_max,
        "windMax": wind_max,
    }
    snow = any("snow" in d.get("flags", []) for d in days)
    flags = []
    if pop_max >= 60:
        flags.append("rain")
    if wind_max >= 9:
        flags.append("wind")
    if tmin is not None and tmin <= 0:
        flags.append("ice")
    if snow:
        flags.append("snow")
    out["flags"] = flags
    return out


# ---------------- 메인 ----------------

def course_grids(course: dict) -> list[tuple[int, int]]:
    grids: list[tuple[int, int]] = []
    for key in ("entry", "exit"):
        p = course.get(key) or {}
        if p.get("lat") is None or p.get("lon") is None:
            continue
        g = latlon_to_grid(float(p["lat"]), float(p["lon"]))
        if g not in grids:
            grids.append(g)
    return grids


# ---------------- 요청 순서 (오래된순 → 동률이면 도시 먼저) ----------------

NEVER_FETCHED_AGE = 10 ** 6  # 기존 값이 없거나 오늘 이후 날짜가 하나도 없는 격자의 '오래됨' 값


def _valid_dates(days: object, today_str: str) -> list[str]:
    """기존 weather.json 값(일별 목록)의 날짜 중 오늘(KST) 이후 날짜만."""
    out: list[str] = []
    if isinstance(days, list):
        for d in days:
            if isinstance(d, dict) and isinstance(d.get("date"), str) and d["date"] >= today_str:
                out.append(d["date"])
    return out


def grid_ages(
    per_course: list[tuple[str, list[tuple[int, int]]]],
    city_grids: list[tuple[str, str, float, float, tuple[int, int]]],
    old_courses: dict,
    old_cities: dict,
    dates: list[str],
) -> dict[tuple[int, int], tuple[int, int]]:
    """
    격자별 오래됨 (age_days, missing_days) 을 기존 data/weather.json 의 코스·도시 값으로 계산한다.
    별도 내부 필드를 저장하지 않고 기존 값의 날짜(오늘~+3일)만 본다.
      - age_days: 기대한 마지막 예보 날짜(dates[-1])에서 기존 값의 마지막 날짜까지 지난 날 수.
        0 이면 가장 최신(오늘~+3일 날짜를 다 채움). 오늘 이후 날짜가 없으면 NEVER_FETCHED_AGE.
      - missing_days: 오늘~+3일 중 기존 값에 빠진 날짜 수.
    한 격자에 코스·도시가 여럿 붙어 있으면 가장 오래된(age·missing 이 큰) 쪽을 쓴다.
    (코스 값은 entry·exit 두 격자의 합쳐진 요약이라, 두 격자 모두 같은 값으로 본다.)
    """
    today_str = dates[0]
    last_date = date.fromisoformat(dates[-1])
    expected = set(dates)
    ages: dict[tuple[int, int], tuple[int, int]] = {}

    def apply(grids: list[tuple[int, int]], days: object) -> None:
        valid = _valid_dates(days, today_str)
        if not valid:
            age, missing = NEVER_FETCHED_AGE, len(dates)
        else:
            latest = date.fromisoformat(max(valid))
            age = max(0, (last_date - latest).days)
            missing = len(expected - set(valid))
        for g in grids:
            prev = ages.get(g)
            if prev is None or (age, missing) > prev:
                ages[g] = (age, missing)

    for cid, grids in per_course:
        apply(grids, old_courses.get(cid))
    for cid, _name, _lat, _lon, g in city_grids:
        old_city = old_cities.get(cid)
        apply([g], old_city.get("days") if isinstance(old_city, dict) else None)
    return ages


def order_grids_by_age(
    all_grids: list[tuple[int, int]],
    per_course: list[tuple[str, list[tuple[int, int]]]],
    city_grids: list[tuple[str, str, float, float, tuple[int, int]]],
    old_courses: dict,
    old_cities: dict,
    dates: list[str],
) -> tuple[list[tuple[int, int]], dict[tuple[int, int], tuple[int, int]]]:
    """
    격자 요청 순서: 오래된순(age·missing 큰 것 먼저) → 같은 오래됨이면 도시 21곳(CITIES) 격자 먼저
    → 그래도 같으면 원래 순서(코스 순서, 그다음 새 도시 격자).
    """
    ages = grid_ages(per_course, city_grids, old_courses, old_cities, dates)
    city_set = {latlon_to_grid(lat, lon) for _cid, _name, lat, lon in CITIES}

    def key(item: tuple[int, tuple[int, int]]) -> tuple[int, int, int, int]:
        idx, g = item
        age, missing = ages.get(g, (NEVER_FETCHED_AGE, len(dates)))
        return (-age, -missing, 0 if g in city_set else 1, idx)

    ordered = [g for _idx, g in sorted(enumerate(all_grids), key=key)]
    return ordered, ages


def request_order_summary(
    ordered: list[tuple[int, int]],
    ages: dict[tuple[int, int], tuple[int, int]],
) -> str:
    """로그용 요청 순서 요약."""
    city_set = {latlon_to_grid(lat, lon) for _cid, _name, lat, lon in CITIES}
    never = sum(1 for g in ordered if ages.get(g, (NEVER_FETCHED_AGE, 0))[0] >= NEVER_FETCHED_AGE)
    late = sum(1 for g in ordered if 0 < ages.get(g, (0, 0))[0] < NEVER_FETCHED_AGE)
    fresh = len(ordered) - never - late
    city_n = sum(1 for g in ordered if g in city_set)
    head = ", ".join(f"({g[0]},{g[1]})" for g in ordered[:3])
    return (
        f"요청 순서: 격자 {len(ordered)}개 오래된순 — 기존 값 없음 {never} · 1일 이상 오래됨 {late} · "
        f"오늘 날짜 있음 {fresh}; 같은 오래됨이면 도시 격자 {city_n}개 먼저 (앞 3곳: {head})"
    )


def _load_old_weather() -> tuple[dict, dict]:
    """기존 data/weather.json 의 courses·cities (없거나 깨졌으면 빈 dict)."""
    if not OUT.exists():
        return {}, {}
    try:
        with open(OUT, encoding="utf-8") as f:
            old = json.load(f)
    except Exception:  # noqa: BLE001
        return {}, {}
    if not isinstance(old, dict):
        return {}, {}
    old_courses = old.get("courses")
    old_cities = old.get("cities")
    return (
        old_courses if isinstance(old_courses, dict) else {},
        old_cities if isinstance(old_cities, dict) else {},
    )


def _recent_days(days: object, today_str: str) -> list[dict]:
    """기존 값에서 오늘(KST) 이전 날짜를 제거한 일별 목록. 오늘 이후만 남긴다."""
    if not isinstance(days, list):
        return []
    return [
        d
        for d in days
        if isinstance(d, dict) and isinstance(d.get("date"), str) and d["date"] >= today_str
    ]


def build(now: datetime) -> tuple[dict, dict]:
    """weather.json 내용과 카운터 반환."""
    _reset_run_state()

    with open(COURSES, encoding="utf-8") as f:
        courses_data = json.load(f)
    courses = courses_data.get("courses") or []

    # 코스별 격자 + 전체 고유 격자
    per_course: list[tuple[str, list[tuple[int, int]]]] = []
    all_grids: list[tuple[int, int]] = []
    for c in courses:
        cid = c.get("id")
        if not cid:
            continue
        grids = course_grids(c)
        per_course.append((cid, grids))
        for g in grids:
            if g not in all_grids:
                all_grids.append(g)

    # 도시별 격자 — 코스 격자와 겹치면 all_grids 에 다시 넣지 않는다(호출은 격자당 1번)
    city_grids: list[tuple[str, str, float, float, tuple[int, int]]] = []
    new_city_grids = 0
    for cid, name, lat, lon in CITIES:
        g = latlon_to_grid(lat, lon)
        city_grids.append((cid, name, lat, lon, g))
        if g not in all_grids:
            all_grids.append(g)
            new_city_grids += 1

    old_courses, old_cities = _load_old_weather()

    today = now.astimezone(KST).date()
    today_str = today.isoformat()
    dates = [(today + timedelta(days=i)).isoformat() for i in range(FORECAST_DAYS)]

    # 요청 순서: 기존 weather.json 값 기준 오래된순, 같은 오래됨이면 도시 격자 먼저
    ordered_grids, grid_ages_map = order_grids_by_age(
        all_grids, per_course, city_grids, old_courses, old_cities, dates
    )

    bases = base_times(now)
    log(f"기준 시각(KST): {now.astimezone(KST).isoformat(timespec='seconds')}")
    log(f"발표 시각: 최신 {bases[0]:%Y%m%d %H%M} / 이전 {bases[1]:%Y%m%d %H%M}")
    log(
        f"코스 {len(per_course)}개, 도시 {len(city_grids)}곳(새 격자 {new_city_grids}개), "
        f"격자 {len(all_grids)}개 (순차 {MAX_WORKERS}, 시간 예산 {TIME_BUDGET:.0f}초)"
    )
    log(request_order_summary(ordered_grids, grid_ages_map))

    fetched = fetch_all_grids(ordered_grids, bases)
    grid_items: dict[tuple[int, int], list[dict]] = fetched["grid_items"]
    grid_base: dict[tuple[int, int], datetime] = fetched["grid_base"]
    failed_grids: list[tuple[int, int]] = fetched["failed"]
    skipped_grids: list[tuple[int, int]] = fetched["skipped"]

    out_courses: dict[str, list[dict]] = {}
    refreshed_courses = 0
    kept_course_ids: list[str] = []
    expired_courses = 0
    for cid, grids in per_course:
        ok_grids = [g for g in grids if g in grid_items]
        days_out: list[dict] = []
        if ok_grids:
            for date_str in dates:
                day_parts = []
                for g in ok_grids:
                    s = summarize_grid_day(grid_items[g], date_str)
                    if s is not None:
                        day_parts.append(s)
                if day_parts:
                    days_out.append(merge_day_summaries(day_parts))
        if days_out:
            out_courses[cid] = days_out
            refreshed_courses += 1
            continue
        # 못 받은 코스 → 기존 값 유지(오늘 이전 날짜 제거)
        kept_days = _recent_days(old_courses.get(cid), today_str)
        if kept_days:
            out_courses[cid] = kept_days
            kept_course_ids.append(cid)
        elif cid in old_courses:
            expired_courses += 1

    # 도시 날씨 — 도시는 격자 하나라 merge 없이 summarize_grid_day 그대로
    out_cities: dict[str, dict] = {}
    refreshed_cities = 0
    kept_city_ids: list[str] = []
    expired_cities = 0
    for cid, name, lat, lon, g in city_grids:
        days_out = []
        if g in grid_items:
            for date_str in dates:
                s = summarize_grid_day(grid_items[g], date_str)
                if s is not None:
                    days_out.append(s)
        if days_out:
            out_cities[cid] = {
                "name": name,
                "lat": lat,
                "lon": lon,
                "days": days_out,
            }
            refreshed_cities += 1
            continue
        # 못 받은 도시 → 기존 값 유지(오늘 이전 날짜 제거)
        old_city = old_cities.get(cid)
        kept_days = _recent_days(old_city.get("days") if isinstance(old_city, dict) else None, today_str)
        if kept_days and isinstance(old_city, dict):
            kept_city = dict(old_city)
            kept_city["days"] = kept_days
            out_cities[cid] = kept_city
            kept_city_ids.append(cid)
        elif cid in old_cities:
            expired_cities += 1

    # base 는 이번에 받은 격자 기준
    used_bases = [grid_base[g] for g in grid_items]
    base = max(used_bases) if used_bases else bases[0]
    payload = {
        "generatedAt": now.astimezone(KST).isoformat(timespec="seconds"),
        "base": f"{base:%Y%m%d %H%M}",
        "source": SOURCE,
        "courses": out_courses,
        "cities": out_cities,
    }
    stats = {
        "grids": len(all_grids),
        "calls": call_count,
        "refreshed_grids": len(grid_items),
        "failed_grids": len(failed_grids),
        "skipped_grids": len(skipped_grids),
        "retried_grids": fetched["retried"],
        "retry_success": fetched["retry_ok"],
        "budget_hit": _budget_hit,
        "elapsed": time.monotonic() - START_TIME,
        "refreshed_courses": refreshed_courses,
        "kept_courses": len(kept_course_ids),
        "expired_courses": expired_courses,
        "kept_course_ids": kept_course_ids,
        "refreshed_cities": refreshed_cities,
        "kept_cities": len(kept_city_ids),
        "expired_cities": expired_cities,
        "kept_city_ids": kept_city_ids,
        "cities": len(out_cities),
        "missing_cities": [c[0] for c in city_grids if c[0] not in out_cities],
    }
    return payload, stats


def main() -> int:
    if not SERVICE_KEY:
        log("오류: 환경변수 KMA_SERVICE_KEY 가 비어 있습니다.")
        return 1

    now = datetime.now(KST)
    try:
        payload, stats = build(now)
    except AuthError as e:
        log(f"인증 키 오류로 중단: resultCode={e.code}, resultMsg={e.msg}")
        return 1
    except OutageError as e:
        log(f"기상청 응답 없음으로 중단({e}). 기존 data/weather.json 을 유지합니다.")
        return 1
    except Exception as e:  # noqa: BLE001
        log(f"오류: {type(e).__name__}: {mask(e)}")
        return 1

    log(
        f"격자 수: {stats['grids']}, 갱신 격자: {stats['refreshed_grids']}, 호출 수: {stats['calls']}, "
        f"실패 수: {stats['failed_grids']}, 미시도: {stats['skipped_grids']}, "
        f"재시도: {stats['retried_grids']}개(성공 {stats['retry_success']})"
    )
    log(
        f"소요: {stats['elapsed']:.1f}초 / 예산 {TIME_BUDGET:.0f}초"
        + (" — 시간 예산 도달로 새 격자 요청 중단" if stats["budget_hit"] else "")
    )
    log(
        f"갱신 {stats['refreshed_courses'] + stats['refreshed_cities']} / 유지 {stats['kept_courses'] + stats['kept_cities']} "
        f"— 코스: 갱신 {stats['refreshed_courses']} / 유지 {stats['kept_courses']} (지난 날짜 제외 {stats['expired_courses']}), "
        f"도시: 갱신 {stats['refreshed_cities']} / 유지 {stats['kept_cities']} (지난 날짜 제외 {stats['expired_cities']}), "
        f"격자: 갱신 {stats['refreshed_grids']} / 전체 {stats['grids']}"
    )
    if stats["kept_course_ids"]:
        log(f"  유지 코스: {', '.join(stats['kept_course_ids'])}")
    if stats["kept_city_ids"]:
        log(f"  유지 도시: {', '.join(stats['kept_city_ids'])}")
    log(f"도시 날씨: {stats['cities']}/{len(CITIES)}개" + (
        f" (누락: {', '.join(stats['missing_cities'])})" if stats["missing_cities"] else ""
    ))

    if stats["refreshed_courses"] == 0:
        log("오류: 날씨를 받은 코스가 없습니다. 기존 data/weather.json 을 유지합니다.")
        return 1

    BODY_KEYS = ("base", "source", "courses", "cities")
    new_body = {k: payload[k] for k in BODY_KEYS}
    if OUT.exists():
        try:
            with open(OUT, encoding="utf-8") as f:
                old = json.load(f)
            old_body = {k: old.get(k) for k in BODY_KEYS}
        except Exception:  # noqa: BLE001
            old_body = None
        if old_body == new_body:
            log("내용 변경 없음 — data/weather.json 을 덮어쓰지 않습니다.")
            return 0

    OUT.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    try:
        shown = OUT.relative_to(ROOT)
    except ValueError:
        shown = OUT
    log(
        f"저장: {shown} (코스 {len(payload['courses'])}개, 도시 {len(payload['cities'])}개, "
        f"base {payload['base']})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
