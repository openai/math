module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Clash
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Expand
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Match

/-!
# Setting up a player in a chamber

Notation for the proof of `AntiTheory`.

* `Seat` picks the pair and spectator diagonals. Normalized widths.
* `Leg` also picks the chamber and phase (including the Gaussian
  action with sign). Physical widths.
* Player in this leg:
  - Vertical pen over a tail `lane`, horizontal bundle at fixed width.
  - Its cut is the two-active-pair event kernel plus the wall image.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF
open scoped Quaternion

/-- Active pair and spectator diagonals. -/
structure Seat (p : Finset Pos) where
  pin : Pin p
  y : HMat ℕ
  z : HMat ℕ

variable {p : Finset Pos}

namespace Seat
variable (s : Seat p)

def Y (a : ℚ) : HMat ℕ :=
  a • HMat.diagId (yAxes s.pin.pair) + s.y

def Z (b : ℚ) : HMat ℕ :=
  b • HMat.diagId (zAxes s.pin.pair) + s.z

abbrev first := s.Y 101
abbrev last := s.Y wide

def middle := s.first + (copies : ℚ) • s.pin.vy (-qi)

def short (q : ℍ) := s.Z 100 - (3 : ℚ) • s.pin.vz q

def row (q : ℍ) : QRow ℕ :=
  QMat.unitRow s.pin.y.a + QMat.scalar q * QMat.unitRow s.pin.x.a

def vol := volume s.pin.rest (s.y + s.z)

def bill (q : ℍ) (f : HMat ℕ → ℝ) (u) :=
  f (u + s.Z 100) - f (u + s.short q)

def signal (q : ℍ) (f : HMat ℕ → ℝ) :=
  s.pin.mixed q f (s.last + s.Z 100)

structure OK : Prop where
  split : Split s.pin.rest s.y s.z
  color {x} : x ∈ p → x.src = .M

end Seat

abbrev Site := Curve.aux.dyadic

/-- `mate` is the negative of the chosen Gaussian rotation. -/
structure Gaussian (s : Seat p) (E : Curve) (q : ℍ) (mate : Site → Site) : Prop where
  sign : q = -qi ∨ q = qi
  perm : Function.Bijective mate
  wall (g : ℕ → Site) :
    E.Matches .M (zAxes s.pin.pair) (s.row q)
      ((g s.pin.y.a - mate (g s.pin.x.a) : Site).val)
      (fun i => (g i).val)

variable {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P]

structure Leg (v : VMark T .M W P) (p : Finset Pos) (m : Matchup T W Site) where
  seat : Seat p
  k : Chamber
  q : ℍ
  mate : Site → Site

namespace Leg

variable {v : VMark T .M W P} {m : Matchup T W Site} (L : Leg v p m)

/-- Base of the vertical lane. -/
def base := L.k.s • (1/2 : ℚ) • L.seat.first

/-- Vertical lane above half the first width. -/
def lane : Set (HMat ℕ) :=
  {u | (u - L.base).PD (yAxes p)}

/-- Horizontal target and shortened widths. -/
def target := L.k.c • L.seat.Z 100

def short := L.k.c • L.seat.short L.q

def yRank : ℝ :=
  L.k.B.mass * (L.k.s : ℝ)^p.card * volY L.seat.pin.rest L.seat.y

def zRank : ℝ :=
  (L.k.c : ℝ)^p.card * volZ L.seat.pin.rest L.seat.z * 100^2

/-- Vertical pen in lane. -/
def vertical : Pen T W.C := (v.vertical L.k.B 1).over L.lane

def vert : Pen T W.C := L.vertical.red (W.place m.p) m.d

def axisH (_L : Leg v p m) (c : HMat ℕ) : W.C.Ob :=
  (W.place m.p).red m.d (W.horiz T.E c)

/-- Arena pen at horizontal width c. -/
def split (c : HMat ℕ) := L.vert.tensR (L.axisH c)

def stroke : W.C.Arr :=
  W.actAt T.E m.p m.d L.short L.target
    (LitMult.wall T.E .M (L.seat.row L.q) 0 (3 * L.k.c))

def wall (u) := (L.vert.obj u).id * L.stroke

def vPacket (u : HMat ℕ) (i : ℕ) : Site → ℝ → W.C.Cut :=
  (v.q.rf u).specPacket m.p m.d (v.q.axes u i) L.k.B 1

def hPacket (i : ℕ) : Site → ℝ → W.C.Cut :=
  W.hdyAt T.E .M m.p m.d L.target i

def vGaze (u : HMat ℕ) : Gaze W.C Site :=
  ⟨L.vPacket u L.seat.pin.x.b, L.vPacket u L.seat.pin.y.b, L.mate, L.k.s⟩

def hGaze : Gaze W.C Site :=
  ⟨L.hPacket L.seat.pin.x.a, L.hPacket L.seat.pin.y.a, L.mate, L.k.c⟩

variable [T.CoreBridge]

def reading : HMat ℕ → ℝ := (L.k.readings v p).pair L.seat.pin

def event := L.k.event L.seat.pin.pair

def slot := v.eventSlot (zAxes p) L.k.B 1 (pairing p) L.event

def generic := v.eventKer (zAxes p) L.k.B 1 (pairing p) L.event

def slotRed := L.slot.red (W.place m.p) m.d

def kernel := L.slot.spec (W.place m.p) m.d L.generic

/-- Event kernel, sliced at horizontal width c. -/
def cut (c u : HMat ℕ) := L.kernel (u + c)

/-- Canonical player in this leg. -/
def player : Player m where
  vert := L.vertical
  horiz := W.horiz T.E L.target
  up := L.vGaze m.finish
  across := L.hGaze
  cut u := L.cut L.target u ⊔ (L.wall u).im

structure Ready (K : ℝ) : Prop where
  ses : Session v p K
  seat : L.seat.OK
  k : L.k.Good
  gauss : Gaussian L.seat T.E L.q L.mate
  prime : m.p ∈ P
  pos : 0 < m.d
  mid : m.mid = L.k.s • L.seat.middle
  finish : m.finish = L.k.s • L.seat.last

end Leg
end OAI.NumberTheory.BSD.RADCOM.Paired
