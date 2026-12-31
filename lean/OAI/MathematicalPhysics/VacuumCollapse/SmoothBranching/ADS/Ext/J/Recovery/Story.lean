module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRecoveryKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Totals

/-!
# Low recovery predicates

Intermediate information used for recovering the full equations after solving
for the traces, secular payments etc. (ADS jbelt, recovery):

* `Story`: exact equations on individual tones, including the slot and trace
  readings used by the tuning step;
* `Delivery`: relation between the residuals in that decomposition and the
  through-residual (effective Einstein density on the studio), and a Ward gain.

On each half, `D` here is the density defect of the raw equations (so it
already accounts for the exterior equation being subtracted on the active side).
Near MID it can still need correction by an interpolation mismatch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]

/-- Baseline wage in recovery. -/
def basicWage (s : Stage) (b : Book) : Wage b where
  strike _ := s.fy (0.9 * s.cost)
  pace _ := s.fy (0.9 * s.cost)
  reset := s.fy (0.9 * s.cost)
  thru := s.fy (s.v 231.4)
  needle := s.fy (0.9 * s.cost)

/-- Baseline prices, non-DC prices, and lower bound enabling
us to pass from secular payments to actual slot residuals. -/
structure Report (s : Stage) {b : Book} (r : Row b) : Prop where
  low (a) : Low (s.fy (s.v 230.20)) (r.strike a 0)
  strike (a i) : i ≠ 0 → Price (s.fy (s.v 231.4)) (r.strike a i)
  pace (j i) : i ≠ 0 → Price (s.fy (s.v 231.4)) (r.pace j i)
  needle (i) : i ≠ 0 → Price (s.fy (s.v 231.4)) (r.needle i)
  basic : (basicWage s b).Pays r

/-- Left and right edges, Penrose coordinates. -/
def left (s : Stage) : K := s.other / s.α
def right (s : Stage) : K := s.edge / s.α

/-- Penrose strip between testing edges. -/
def strip (s : Stage) : Set K4 := {X | left s ≤ X 2 ∧ X 2 ≤ right s}

/-- Half of the cradle, allowing an overlap at MID. -/
def half (s : Stage) (c : Chamber) (e : ℤˣ) : Set K4 :=
  c.lowΩ s ∩ Soft.verge s (e : ℤ)

/-- Temporal character. -/
def tone (s : Stage) (i : Beat) (X : K4) : KC :=
  KC.phase (s.sound i * s.frame.t X)

def pin (s : Stage) (G : Rest) (b : Book) (a : Atom b) :=
  (s.keys G).pin (b.letterNote s a)

/-- Slot pin at an offset. -/
def sticker (s : Stage) (G : Rest) (b : Book) (a : Atom b) (j : Beat) : MF :=
  s.frame.modulate (s.sound j) (pin s G b a)

/-- Flux moment at a beat in Penrose coordinates. -/
def moment (s : Stage) (j : Beat) (V : K4 → Fin 4 → KC) : KC :=
  pave fun X => tone s (-j) X * ((s.α * s.ct) • V X 0 + s.τ • V X 3)

abbrev Sides (σ : Type) (b : Book) (F : Type) :=
  ℤˣ → Degree σ → Ink b.Wave → Beat → F

variable {σ : Type} {b : Book}

/-- Degree of a strike. -/
abbrev cost (b : Book) (a : Atom b) : Degree σ :=
  Degree.ofToken (.wave (b.weight a.2))

/-- Current after the wing cutoff. -/
def breeze (s : Stage) (T : Tree σ b) (l : b.Wave → K) :
    Sides σ b (K4 → Fin 4 → KC) :=
  fun e d m i X => wing s e (X 2) • T.theta l e d m i X

variable [Finite σ]

/-- Cell allowed to carry an output term. -/
def Fits (s : Stage) (b : Book) (d : Degree σ) (m : Ink b.Wave) (i : Beat) :=
  m.card ≤ d.size ∧ Soft.Tick s i

/-- Conditions on a table of fields. -/
structure Tables {F A : Type} [Reps F A] [Arcs F] [Zero F] [SMul KC F]
    (s : Stage) (n : ℕ) (f : Sides σ b (K4 → F)) : Prop where
  lifts (e d) (hd : d.size ≤ n) :
    Lifts (fun z : Ink b.Wave × Beat × K4 => f e d z.1 z.2.1 z.2.2)
  fits (e d) (hd : d.size ≤ n) (m i) : f e d m i ≠ 0 → Fits s b d m i
  cane (e d) (hd : d.size ≤ n) (m i) : b.Cane s m (s.sound i) (f e d m i)
  width (e d) (hd : d.size ≤ n) (m i) : UniformZ (s.fy (s.v 202)) (f e d m i)

open Classical in
/-- Hard equations: the defect tested in light gauge is exactly the slot residual;
listening at the slot (on that slot's side) gives the prescribed amplitude. -/
def HardEq (s : Stage) (G : Rest) (c : Chamber) (r : Row b)
    (d : Degree σ) (m : Ink b.Wave) (i : Beat)
    (g D : ℤˣ → MF) (sec : KC) : Prop :=
  (∀ e, Light (g e)) ∧
  match b.slot s (freq s b m i) with
  | none =>
      sec = 0 ∧ ∀ e, Set.EqOn (keepOff 1 (D e)) 0 (half s c e)
  | some (a,j) =>
      let Y := sticker s G b a j
      (∀ e, Set.EqOn (keepOff 1 (D e)) (sec • Y) (half s c e)) ∧
      listen Y (g (b.side a.2)) =
        if d = cost b a ∧ m = {a} then r.strike a i else 0

/-- Soft equations and trace-gauge condition on the overlap. -/
def SoftEq (s : Stage) (c : Chamber) (g D : ℤˣ → MF) (sec : KC) : Prop :=
  sec = 0 ∧
  (∀ e, Set.EqOn (keepOff 2 (D e)) 0 (half s c e)) ∧
  ∀ X, |Soft.lane s X| ≤ 2 → ∀ j, (g 1 - g (-1)) X 2 j = 0

open Classical in
/-- The equation and readout content of one cell. -/
structure Cell (s : Stage) (G : Rest) (c : Chamber) (r : Row b)
    (T : Tree σ b) (D : Sides σ b MF) (d : Degree σ) (m : Ink b.Wave) (i : Beat) :
    Prop where
  sym (e) : SymF (T.g e d m i)
  symD (e) : SymF (D e d m i)
  fits : T.sec d m i ≠ 0 → Fits s b d m i
  sector : T.sec d m i ≠ 0 → b.Sector s m
  soft : (freq s b m i).2 = 0 →
    SoftEq s c (fun e => T.g e d m i) (fun e => D e d m i) (T.sec d m i)
  hard : (freq s b m i).2 ≠ 0 →
    HardEq s G c r d m i (fun e => T.g e d m i) (fun e => D e d m i) (T.sec d m i)
  jump :
    let k := i + b.cue m
    T.jump d m i =
      if b.Clear m then Soft.sight s k (Soft.mid s G k (T.g 1 d m i - T.g (-1) d m i))
      else 0
  ww {l : b.Wave → K} : Rot s b l →
    let k := i + b.cue m
    T.ww d m i l =
      if b.Clear m ∧ k.1 = 0 then ∑ e, moment s k (breeze s T l e d m i)
      else 0

open Classical in
/-- Exact equations and measurement rules. -/
structure Story (s : Stage) (G : Rest) (c : Chamber) (r : Row b) (n : ℕ)
    (T : Tree σ b) (D : Sides σ b MF) : Prop where
  metric : Tables s n T.g
  defect : Tables s n D
  current {l : b.Wave → K} : Rot s b l → Tables s n (T.theta l)
  base (e m i) :
    T.g e 0 m i = if m = 0 ∧ i = 0 then (G.pen s.α).gc else 0
  cell (d : Degree σ) (hd : d.size ≤ n) (m i) : Cell s G c r T D d m i
  sec (d : Degree σ) (hd : d.size ≤ n) : Lifts (Function.uncurry (T.sec d))
  pay_shape (a) (d : Degree σ) (hd : d.size ≤ n) (m i) :
    T.pay d m i a ≠ 0 → a ∈ m ∧ cost b a ≤ d
  pay (a) (d : Degree σ) (hd : d.size < n) (m i) :
    T.pay (d + cost b a) (m + {a}) i a =
      if b.Clear (m + {a}) ∧ (i + b.cue (m + {a})).1 = 0 then
        ∫ᶻ j, r.strike a j * T.sec d m (i-j) ∂s.beats
      else 0

/-! ## Physical comparison -/

/-- Averaging on an axial box of `N` periods. -/
def axial (s : Stage) (N : K) (f : K4 → KC) (X : K4) :=
  ∫ᶻ x, f (X + shift4 0 (x * (2 * K.pi / (s.α^2 * s.cu * s.axial)) * N) 0) ∂unitZ

/-- Rotating the waves on one side and realizing. -/
def tint (s : Stage) (n : ℕ) (v : Speed b) (T : Tree σ b) (l : b.Wave → K) (e : ℤˣ) : MF :=
  send s n v fun d m i => (KC.I * ((m.word.dot l : K) : KC)) • T.g e d m i

/-- Coordinate divergence (`EE.Spot.div`). -/
abbrev div (V : K4 → Fin 4 → KC) (X : K4) : KC := ∑ i, Cal.D i (fun x => V x i) X

/-- Quantity controlled in axial average by the Ward argument. -/
def balance (s : Stage) (n : ℕ) (v : Speed b) (T : Tree σ b)
    (l : b.Wave → K) (e : ℤˣ) (F : MF) (X : K4) :=
  EE.pair (F X) (wing s e (X 2) • tint s n v T l e X) +
    div (send s n v (breeze s T l e)) X

def splice (s : Stage) (h : ℤˣ → MF) : MF :=
  fun X =>
    let k := snap (Soft.lane s X)
    (1 - k) • h (-1) X + k • h 1 X

/-- Physical comparison rules for the metric and the effective density. -/
structure Opening (s : Stage) (G : Rest) (c : Chamber) (g F : MF)
    (h D : ℤˣ → MF) : Prop where
  splice : Set.EqOn g (splice s h) (c.lowΩ s)
  gap (e) :
    let E := Raw.E ((G.pen s.α).lam)
    Raw.PriceOn (half s c e) (40.84 * c.p)
      (D e - F - (E (h e) - E g))
  active (X : K4) : X 2 = left s → Price (40.84 * c.p) (D (-1) X)
  quiet : ∃ leak : KC, ∀ X : K4, X 2 = right s → ∀ j,
    Price (40.84 * c.p) (2 * ((D 1 X * g X) 2 j) - if j = 1 then leak else 0)

/-- Physical comparison and Ward gain. Inputs `g` and `F` here Cartesian. -/
structure Delivery (s : Stage) (G : Rest) (c : Chamber) (n : ℕ) (v : Speed b)
    (T : Tree σ b) (D : Sides σ b MF) (g F : MF) : Prop where
  opening : Opening s G c (c.pullG s g) (c.carry s F)
    (fun e => send s n v (T.g e)) (fun e => send s n v (D e))
  ward {l : b.Wave → K} : Rot s b l →
    ∀ {p}, p ≤ 40.65 * c.p → Raw.PriceOn (c.lowTrail s) p F →
      ∀ (e) (X) (_ : X ∈ strip s) (N : K), IntK N → 0 < N →
        Price (p + s.fy (s.v 231.4))
          (axial s N (balance s n v T l e (c.carry s F)) X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
