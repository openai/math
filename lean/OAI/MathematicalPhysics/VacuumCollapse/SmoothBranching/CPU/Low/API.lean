module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Defs

/-!
# Low servo: analytic contracts (Cg; autonomous version Vf)

*The station.* `WakeOk` says the station has excellent discrimination
of the recent past versus the future of the tape: exponential weights
all the way from slightly negative to very positive slopes can pass
through playback and be used for estimating the body and records.
In particular, future packets can be almost invisible already before
they are due (and need not belong to a retarded forcing problem).
`FuelOk` is the ordinary force-response property.
`MeterOk` is the rank condition on sensor banks, tested modulo the
glints (stabilizer). The exponentially bounded tests here correspond
to testing a whole bright operator in the station limit, not testing an
isolated page. Measurements see the actual playback.

*The join.* `TablesOk`: the matching equation coefficients in the
algebra of words. These specifications are after projection onto
the slow output space; an obstruction solve can give this
projection equivalently to matching at check.

*The servo.* `ProgramOk`, `ServoOk`, `AnchorOk`: the row programming
(independent of forcing); the resulting causal field; and the match at
first order on windows using a local record of packets (the anchor).
Through these anchors one can compare both the field and high-frequency
waves against actual station solutions on each window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Param Cal Weyl
open scoped Matrix.Norms.Elementwise ContDiff

/-! ## Station -/

/-- Dilation and rotation rates in the prescribed range, varying negligibly. -/
class RatesOk [Device] [Playback] : Prop where
  valid [Scale] {z : Hy Plate} : AlivePlate z → Ev ((rates z).Valid invHalf)
  bound [Scale] {z : Hy Plate} : AlivePlate z → Lim ‖rates z‖
  speed [Scale] {z : Hy Plate} : AlivePlate z → Ev (|(rates z).κ⁻¹ - S| ≤ 10)
  close [Scale] {z z' : Hy Plate} : AlivePlate z → AlivePlate z' → Ev (cal.Adj z z') →
    ‖rates z - rates z'‖ ≺[powb] 1

/-- Depth of the page words is within the sensing range. -/
def Short (w : Hy (ℤ → EndW)) : Prop :=
  ∀ p : Hy ℤ, Ev ((w p).depth ≤ senseDepth)

/-- A pure word. -/
def Glint (Z : Hy EndW) : Prop := Ev (WOp.glint invHalf Z = Z)

/-- Playback bounds at one slice. -/
structure Observed [Device] [Scale] (k : Hy ℕ) (t a : Hy ℝ) (v : Hy Pair) : Prop where
  fld : FldJet k t a v.1
  ind : Jet (kReader+1) 0 a v.2 t
  depth : Ev ((v.2 t).depth ≤ ellDepth)

/-- Negligible at a slice (values only). -/
def Ghost [Device] [Scale] (t : Hy ℝ) (v : Hy Pair) : Prop :=
  (∀ x : Hy (V 4), InCh x → Ev (x 0 = t) → ‖v.1 x‖ ≺[powb] 1) ∧
  ‖v.2 t‖ ≺[powb] 1

/-- Playback bound at exponential rate r in longitudinal units. -/
def WakeAt [Device] [Playback] (k : Hy ℕ) (r : Hy ℝ) : Prop :=
  ∀ [Scale] (z : Hy Plate) (t a : Hy ℝ) (w : Hy (ℤ → EndW)),
    AlivePlate z → Alive t → Std YY a → Short w →
    (∀ p : Hy ℤ, ‖w p‖ ≲[sub] hh ^ a * Real.exp (r * (rates z).κ * (cal.time p - t))) →
    Observed k t a (wake z w)

/-- The station response to tape variation. -/
class WakeOk [Device] [Playback] : Prop where
  past : WakeAt health (-(α ^ 9))
  flat : WakeAt health 0
  slope : WakeAt healthLo (900 * A)
  steep : WakeAt (kReader+1) B
  pure [Scale] {z : Hy Plate} : AlivePlate z →
    ∀ (t : Hy ℝ) (Z : Hy EndW), Glint Z → Ev ((shadow z t Z).1 = 0)
  close [Scale] {z z' : Hy Plate} : AlivePlate z → AlivePlate z' → Ev (cal.Adj z z') →
    ∀ (p : Hy ℤ) (t : Hy ℝ), AliveCycle p → NearTime (cal.time p) t →
    ∀ Z : Hy EndW, Ev (Z.depth ≤ senseDepth) → ‖Z‖ ≲[sub] 1 →
      Ghost t (kick z p Z - kick z' p Z)

/-- The ordinary force response; estimates for a cycle at a time.
It suffices to assume fading tails and coherence for inputs in the
full force ball. -/
class FuelOk [Device] [Playback] : Prop where
  bound [Scale] {z : Hy Plate} {p : Hy ℤ} : AlivePlate z → AliveCycle p →
    ∀ (a : Hy ℝ) (R : Hy Fld), Std YY a → Ev (ContDiff ℝ ∞ R) →
      (∀ t : Hy ℝ, Lim (t - cal.time p) → FldJet (S+1000) t a R) →
    ∀ t : Hy ℝ, Ev (|t - cal.time p| ≤ L^4) →
      Observed health t a (fuel z p R)
  fade [Scale] {z : Hy Plate} {p : Hy ℤ} {R : Hy Fld} :
    AlivePlate z → AliveCycle p → Force A R →
    ∀ t : Hy ℝ, Ev (|t - cal.time p| ≤ L^4) →
      ((¬ NearTime (cal.time p) t) ∨ (¬ Lim (max (cal.time p - t) 0))) →
      Ghost t (fuel z p R)
  close [Scale] {z z' : Hy Plate} : AlivePlate z → AlivePlate z' → Ev (cal.Adj z z') →
    ∀ (p : Hy ℤ) (t : Hy ℝ), AliveCycle p → NearTime (cal.time p) t →
    ∀ R : Hy Fld, Force A R → Ghost t (fuel z p R - fuel z' p R)

/-- Sensor test, at an edge t. The input looks locally like
the transport of Z; outside, it can be arbitrary with prescribed
exponential bounds. -/
structure Test [Device] [Playback] (z : Hy Plate) (t : Hy ℝ) (w : Hy (ℤ → EndW))
    (Z : Hy EndW) : Prop where
  short : Short w
  growth (p : Hy ℤ) :
    ‖w p‖ ≲[Budget.level YY]
      Real.exp (-(α ^ 9 / 2) * (rates z).κ * (cal.time p - t)) +
      Real.exp ((B / 2 : ℝ) * (rates z).κ * (cal.time p - t))
  depth : Ev (Z.depth ≤ senseDepth)
  bound : Lim ‖Z‖
  bright : Ev (Z.On (fun u => u.gain (rates z).weight ≤ α ^ 9 / 8))
  centered (p : Hy ℤ) : Lim (cal.time p - t) →
    ‖w p - (rates z).move (cal.time p - t) Z‖ ≺[Budget.level YY] 1

/-- Rank condition at each axis and offset. -/
class MeterOk [Device] [Meter] [Playback] : Prop where
  rank [Scale] {i : Hy ℤ} : AliveStack i →
    ∀ (a : Hy TT) (c : Hy ℕ), Ev (c ≤ laneN) →
    ∀ (w : Hy (ℤ → EndW)) (Z : Hy EndW),
      Test (cal.labelStack i) (edge (i - c)) w Z →
      let m : Hy Fld := (wake (cal.labelStack i) w).1
      (∀ n : Hy ℕ, Ev (n < laneR) → Lim (hear i (a, some (c,n)) m)) ∧
      ((∀ n : Hy ℕ, Ev (n < laneR) → hear i (a, some (c,n)) m ≺[Budget.level YY] 1) →
        ‖Z - WOp.glint invHalf Z‖ ≺[Budget.level YY] 1)

/-! ## Matching coefficients -/

/-- Column along one of the axes. -/
def axis (U : Matrix TT TT ℝ) (l : Lane) : WOp TT Unit :=
  WOp.C (Matrix.of fun i _ => U i l.a)

section

variable [Device] [Tables] [Scale]

/-- The nominal and linearized receiving table.
The pure-word test is the combination of indirect and direct
changes of packet when the tape perturbation is pure. -/
structure Reception [Playback] (i : Hy ℤ) : Prop where
  depth0 : Ev ((recv0 i).depth ≤ colDepth)
  depth1 {v : Hy Pair} : ReadsHere i 0 v → Ev ((recv1 i v).depth ≤ colDepth)
  nom : ‖recv0 i - 1‖ ≲[sub] hh ^ (4 * q0)
  cost {v : Hy Pair} : ReadsHere i 0 v → ‖recv1 i v‖ ≲[sub] hh ^ (-2 : ℝ)
  pure {Z : Hy EndW} : Glint Z → ‖Z‖ ≲[sub] hh ^ (-10 : ℝ) →
    ‖recv1 i (shadow (cal.labelStack i) (origin i) Z) + recv0 i * Z‖
      ≲[sub] hh ^ (1000 * (A : ℝ))

/-- Columns for the nominal and linearized emissions.
In particular, on dark lanes the linearized column of the sensor
reproduces its reading on the addressing axis to high accuracy.
There is no need here to specify the sensors themselves to this
accuracy independently (the rank test on the sensors is only to
infinitesimal errors). -/
structure Transmission [Meter] (i : Hy ℤ) (l : Hy Lane) (U : Hy (Matrix TT TT ℝ)) :
    Prop where
  depth0 : Ev ((send0 i l).depth ≤ colDepth)
  depth1 {m : Hy Fld} : Reads i l 0 m → Ev ((send1 i l m).depth ≤ colDepth)
  nom : Ev (l.2 = none) → ‖send0 i l - axis U l‖ ≲[sub] hh ^ (4 * q0)
  cost {m : Hy Fld} : Reads i l 0 m → ‖send1 i l m‖ ≲[sub] hh ^ (-1 - q0)
  dark : Ev (l.2 ≠ none) → ‖send0 i l‖ ≲[sub] hh ^ (1 + 4 * q0)
  darkCost {m : Hy Fld} : Ev (l.2 ≠ none) → Reads i l 0 m →
    ‖send1 i l m‖ ≲[sub] hh ^ (-q0)
  sensor {m : Hy Fld} : Ev (l.2 ≠ none) → Reads i l (-q0) m →
    ‖send1 i l m - hear i l m • axis U l‖ ≲[sub] hh ^ (4 * q0)

end

class TablesOk [Device] [Meter] [Playback] [Tables] : Prop where
  recv [Scale] {i : Hy ℤ} : AliveStack i → Reception i
  send [Scale] {i : Hy ℤ} : AliveStack i →
    ∃ U V : Hy (Matrix TT TT ℝ), Lim ‖U‖ ∧ Lim ‖V‖ ∧ Ev (V * U = 1) ∧
      ∀ l : Hy Lane, Ev (l ∈ active) → Transmission i l U

/-! ## Result of programming -/

class ProgramOk [Device] [Program] : Prop where
  depth [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l → Ev ((row i l).depth ≤ rowDepth)
  cost [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l → ‖row i l‖ ≲[sub] hh ^ (-10 : ℝ)

/-- The switched field can be used by the solver. -/
class ServoOk [Device] [Servo] : Prop where
  disk {R : Hy Fld} : Force A R → DiskJet health 0 (A - 100) (sw R)
  path [Scale] {c : Hy ℝ} {z : Hy (ℝ → Fld)} : Alive c →
    (∀ t : Hy ℝ, Lim t → Force A (z t)) →
    ChPath c z → ChPath c (fun t => sw (z t))

section

variable [Device] [Playback] [Program] [Tables] [Servo]

/-- An anchor at c: the book and the per-stack perturbations.
Matching at first order uses the sending side and the receiving side
on the station body obtained by playback with these perturbations
and forcing. There are two crucial features:

* In a window, a single plate and excitation are used throughout,
  while the tables (which need not have any coherence) are exactly
  those used for the actual writing jobs in that window.
* The switched field may differ on matters of causality but it
  agrees to high accuracy in slightly fewer derivatives. -/
structure Anchor [Scale] (c : Hy ℝ) (R : Hy Fld) (bk : Hy Book) (x : Hy (ℤ → EndW)) :
    Prop where
  ok : BookOk c bk
  depth (k : Hy ℤ) : Ev ((x k).depth ≤ rowDepth)
  small (k : Hy ℤ) : ‖x k‖ ≲[sub] hh ^ (A - 80 : ℝ)
  direct : Ev (bk.pages = Direct (focus c) x)
  read (t : Hy ℝ) : NearTime c t → PairRead t (A - 100) (play (focus c) R bk)
  smooth : WindowJet c health 0 (A - 100) (play (focus c) R bk).1
  agree : WindowJet c healthLo 0 (100 * A) (sw R - (play (focus c) R bk).1)
  matchEq (i : Hy ℤ) : AliveStack i → NearTime c (start i) →
    let v : Hy Pair := play (focus c) R bk
    ‖(∑ l ∈ active, send1 i l v.1 * row i l) - (recv1 i v + recv0 i * x (dest i))‖
      ≲[sub] hh ^ (100 * (A : ℝ))

class AnchorOk : Prop where
  nominal [Scale] {i : Hy ℤ} : AliveStack i →
    ‖(∑ l ∈ active, send0 i l * row i l) - recv0 i‖ ≲[sub] hh ^ (100 * (A : ℝ))
  anchor [Scale] {c : Hy ℝ} {R : Hy Fld} : Alive c → Force A R →
    ∃ (bk : Hy Book) (x : Hy (ℤ → EndW)), Anchor c R bk x

end

/-! ## Calendar estimates for writes and packets

These estimates can be used independently of matching or of the
programmer's performance. They reduce the pricing of words and
packet frequencies to gains, using the write pitch and small time
losses. Times are always absolute; even the exponential transforms
compare the same times when rates vary across nearby plates.
-/

def stackSpan [Scale] : Hy ℝ := w * Splan * L

section

variable [Device] [Scale]

/-- Timing from a source stack i. -/
structure Dates (i : Hy ℤ) : Prop where
  src_alive : AliveStack (src i)
  dest_alive : AliveStack (dest i)
  start_alive : Alive (start i)
  stop_alive : Alive (stop i)
  edge_alive : Alive (edge i)
  start_near : NearTime (edge i) (start i)
  origin_near : NearTime (start i) (origin i)
  stop_near : NearTime (start i) (stop i)
  write_lag : Lim (start i - edge i - stackSpan / 3)
  check_lag : Lim (stop i - edge i - stackSpan / 2)
  flight : Lim (origin i - start i - (1 - δ) * Splan * L)
  long : Ev (100000 * (A : ℝ) * L ≤ stop i - start i)
  short (t : Hy ℝ) : Ev (t ∈ shortBand i) → NearTime (start i) t
  ear_near {l : Hy Lane} : Ev (l ∈ active) → NearTime (start i) (ear i l)
  wide {l : Hy Lane} : Ev (l ∈ active) →
    ∀ t : Hy ℝ, Ev (t ∈ earBand i l) → NearTime (start i) t
  sense {l : Hy Lane} : Ev (l ∈ active) →
    Lim (cal.time (cal.sense i l) - edge (i - l.offset))

/-- The pages covered by a destination stack k. -/
structure Span (k : Hy ℤ) : Prop where
  pages_alive {p : Hy ℤ} : Ev (p ∈ pages k) → AliveCycle p
  pages_near {p : Hy ℤ} : Ev (p ∈ pages k) → NearTime (edge k) (cal.time p)
  pages_lag {p : Hy ℤ} : Ev (p ∈ pages k) → Ev (|cal.time p - edge k| ≤ 2 * stackSpan)
  card : ↑(pages k).card ≲[sub] 1

end

class DatesOk [Device] : Prop where
  dates [Scale] {i : Hy ℤ} : AliveStack i → Dates i
  span [Scale] {k : Hy ℤ} : AliveStack k → Span k
  trio [Scale] {p : Hy ℤ} : AliveCycle p →
    ∀ k : Hy ℤ, Ev (k ∈ trio p) → AliveStack k ∧ NearTime (cal.time p) (edge k)
  start_label : Ev (∀ i, focus (start i) = cal.labelStack i)
  focus_alive [Scale] {c : Hy ℝ} : Alive c → AlivePlate (focus c)
  focus_adj [Scale] {c t : Hy ℝ} : Alive c → NearTime c t →
    Ev (cal.Adj (focus c) (focus t))

/-- The dilation exponent lies in a given pitch window. -/
def PitchWindow [Scale] [Playback] (lo hi : Hy ℝ) (z : Hy Plate) (d : Hy ℝ) : Prop :=
  ∃ q : Hy ℝ, Std YY q ∧ Ev (q ∈ Set.Icc lo hi) ∧
    Real.exp (d * (rates z).κ) ≐[sub] hh ^ (-q)

section

variable [Device] [Playback] [Scale]

/-- Common flight estimates using the rates of z. -/
structure Flight (z : Hy Plate) : Prop where
  short {d : Hy ℝ} : Ev (|d| ≤ 3 * stackSpan) → PitchWindow (-(4*w)) (4*w) z d
  limited {d : Hy ℝ} : Lim d → Real.exp (d * (rates z).κ) ≐[sub] 1
  stack {i : Hy ℤ} : AliveStack i → ∀ t : Hy ℝ, Ev (t ∈ shortBand i) →
    PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) z (origin i - t)
  page {i : Hy ℤ} : AliveStack i →
    ∀ p : Hy ℤ, Ev (p ∈ pages (dest i)) →
    ∀ t : Hy ℝ, Ev (t ∈ shortBand i) →
      PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) z (cal.time p - t)
  to_near {t u : Hy ℝ} : Real.exp ((u-t) * (rates z).κ) ≐[powb] 1 → NearTime t u
  of_near {t u : Hy ℝ} : NearTime t u → Real.exp ((u-t) * (rates z).κ) ≐[powb] 1
  small {d : Hy ℝ} : Ev (|d| ≤ 3 * stackSpan) →
    ∀ u : Hy Mono, Ev (u.depth ≤ giant 1277) →
      (rates z).moveFactor d u ≲[sub] hh ^ (-(q0 / 100))
  share {k : Hy ℤ} : AliveStack k → ∀ p : Hy ℤ, ‖assign z k p‖ ≲[sub] 1

/-- Sensitivity to flight at nearby rates. -/
structure TwinFlight (z z' : Hy Plate) : Prop where
  m : (rates z).m - (rates z').m ≺[powb] 1
  gain (u : Hy Mono) : Std YY u.depth →
    u.gain (rates z).weight - u.gain (rates z').weight ≺[powb] 1
  rot (d : Hy ℝ) : d ≲[powb] 1 → ‖(rates z).rot d - (rates z').rot d‖ ≺[powb] 1
  exp (d : Hy ℝ) : NearTime 0 d →
    Real.exp (d * (rates z).κ) - Real.exp (d * (rates z').κ) ≺[powb] 1
  dil (d : Hy ℝ) : NearTime 0 d →
    ‖(rates z).dil d - (rates z').dil d‖ ≺[powb] 1
  ratio (d : Hy ℝ) : NearTime 0 d → ∀ u : Hy Mono, Std YY u.depth →
    (rates z).moveFactor d u - (rates z').moveFactor d u ≺[powb] 1
  share {k : Hy ℤ} : AliveStack k → ∀ p : Hy ℤ,
    ‖assign z k p - assign z' k p‖ ≺[powb] 1

end

class FlightOk [Device] [Playback] : Prop where
  at_plate [Scale] {z : Hy Plate} : AlivePlate z → Flight z
  twin [Scale] {z z' : Hy Plate} : AlivePlate z → AlivePlate z' → Ev (cal.Adj z z') →
    TwinFlight z z'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low
