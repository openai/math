module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic

@[expose] public section
noncomputable section

/-! ## Summary of a reset -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE
open Two Final Metric

variable {D : Dim} {T : Type}

/-- At settings fixed, `V` and its witness of left invertibility.
Used also in comparison-tick estimates. -/
structure Response (D : Dim) where
  V : Param →L[ℝ] PC D.d
  left : PC D.d →L[ℝ] Param

/-- First position direction. -/
def first (D : Dim) : PC D.d := (Pi.single 0 1, 0)

structure Response.Good (r : Response D) (B : ℝ) : Prop where
  small : ‖r.V‖ ≤ B
  left_small : ‖r.left‖ ≤ B
  left_apply : ∀ z, r.left (r.V z) = z
  spin : r.V ej = first D

/-- A reset in offset frames. `core` includes the signed through bias of
*all* relevant slots, including specified ones outside this trail. -/
structure Reset (D : Dim) (T : Type) where
  trail : Trail D.d T
  core : Arr D.d
  response : Response D
  laps : ℤ

/-- CE:reset, analytic part. `a` is the reference parameter and `target` the
prescribed longitude increment. `i` and `o` are the two placements, `extra` the
signed through bias for any surrounding instructions.

`L` denotes the large parameter. The length loss uses an exponent smaller
than `k.ρ` so that, in CF, the long excursion dominates the ordinary slots.
-/
structure Reset.Calibrated (r : Reset D T) (k : Knobs) (L : ℝ) (S : Track D.d T)
    (a : Param) (target : ℝ) (i o extra : Arr D.d) : Prop where
  start : r.trail.start = i
  stop : r.trail.stop = o * extra⁻¹ * r.core
  length : r.trail.len ≤ L ^ (k.lo 31500)
  on : r.trail.On S id (a, 0) (L ^ (-0.905 * k.A)) (L ^ k.lo 30100) (L ^ (-k.syn))
  control : Controlled S.gauge r.core id (a, 0) (L ^ (-k.lo 30100)) (L ^ k.lo 30100)
  good : r.response.Good (L ^ k.lo 30100)
  center : r.core.f (a, 0) = 0
  linear : ∀ p z, fderiv ℝ r.core.f (a, 0) (p, z) = z + r.response.V p
  longitude : |r.core.yaw S.gauge (a, 0) - totalYaw r.laps - target| ≤ L ^ (-1.004 * k.A)
  -- From other fields for L > 0 here (lift relation)
  slope : ∀ z, fderiv ℝ (r.core.yaw S.gauge) (a, 0) (0, z) = S.gauge.scale a * z.2 0

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

/-! ## Calibration contract -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE
open Filter NC Two Final

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}

/-- Predictor spec used again for ticks.
`valid` describes which supplied digital inputs are valid;
`dom` is the continuous domain where predictions can be requested. -/
structure PredictTrail {W T : Type} [Encode W] [Encode T] {d : ℕ}
    (r p : ℝ)
    (valid : ℕ → W → Prop)
    (dom : ℕ → W → Set (Loc d))
    (g : ℕ → Prim d)
    (trail : ℕ → W → Trail d T) : Prop where
  len : PredictD r fun n w y => valid n w ∧ y = (trail n w).len
  tag : PredictD r fun n (w, i) y => valid n w ∧ i < (trail n w).len ∧ y = (trail n w).tag i
  loc : Predict r p 100 fun n (w, i) x y =>
    valid n w ∧ i ≤ (trail n w).len ∧ x ∈ dom n w ∧
    y = readout (g n) ((trail n w).loc i) x

inductive Use
  | tick
  | terminal (side : Side)
  deriving DecidableEq

/-- Number of token addresses in a lane. -/
abbrev span (k : Knobs) (n : ℕ) : ℕ := 2 ^ k.width n

namespace Use

def fwd : Use → Bool
  | tick => true
  | terminal side => side

def lane : Use → Bool
  | tick => false
  | terminal _ => true

/-- First token address of the reset, in its lane. -/
def off (u : Use) (k : Knobs) (n : ℕ) : ℕ :=
  match u with
  | tick => span k n / 4
  | terminal true => span k n / 8
  | terminal false => span k n / 2 + span k n / 8

/-- Total length to account for, in tokens (not slots). -/
def total (u : Use) (k : Knobs) (n : ℕ) : ℕ :=
  match u with
  | tick => span k n
  | terminal _ => span k n / 2

def target (u : Use) (k : Knobs) (p : Priv D) : ℝ :=
  match u with
  | tick => scaleL p.n ^ (-0.99 * k.A)
  | terminal true => 2 * Real.pi * p.s.turns k p.n
  | terminal false => 0

end Use

/-- Program for a reset region, with corresponding reset data and
(if relevant) slot index of the long excursion. -/
structure ResetPlan (E : CB.Engine A) where
  ops : Job D → List (CB.Op A)
  run : Priv D → Reset D (Lab.Tag E)
  long : Priv D → ℕ

namespace ResetPlan

variable (P : ResetPlan E) (S : Setup D) (l : Lab E) (k : Knobs) (u : Use)

def Loaded (j : Job D) : Prop :=
  Macro.Deck E (j.boot k) u.lane (u.off k j.n) (P.ops j)

/-- Placement at entry in the direction of tracing. -/
def src (p : Priv D) : Arr D.d :=
  let i := u.off k p.n
  let j := bif u.fwd then i else i + (P.ops p.job).length
  (seat E k p u.lane j 0).arr (l.s p.n)

/-- Placement at exit in the direction of tracing. -/
def dst (p : Priv D) : Arr D.d :=
  let i := u.off k p.n
  let j := bif u.fwd then i + (P.ops p.job).length else i
  (seat E k p u.lane j 0).arr (l.s p.n)

/-- Bias due to through slots outside this region. -/
def extra (j : Job D) : Arr D.d :=
  drift l u.fwd j.n ((u.total k j.n - (P.ops j).length) * E.time (k.width j.n))

/-- Match and clock information about a full reset. At reference spin
and rounded masses the entrance to its long excursion is very nearly at
an exactly matched point. -/
structure Full (p : Priv D) : Prop where
  lt : P.long p < (P.run p).trail.len
  match_near :
    let a := reference l.j k p
    ∃ z, (a, z) ∈ l.longDom p.n ∧
      dist z (((P.run p).trail.loc (P.long p)).f (a, 0)) ≤ scaleL p.n ^ (-k.syn)
  duration : scaleL p.n ^ k.ρ ≤
    (P.run p).core.clock (l.g p.n) (reference l.j k p, 0)

structure Trace (p : Priv D) : Prop where
  calibrated : (P.run p).Calibrated k (scaleL p.n) (l.track u.fwd p.n)
    (reference l.j k p) (u.target k p) (P.src l k u p) (P.dst l k u p)
    (P.extra l k u p.job)
  special : ∀ i < (P.run p).trail.len,
    (P.run p).trail.tag i = Lab.special E ↔ u = .tick ∧ i = P.long p
  full : u = .tick → P.Full l k p

def Valid (n : ℕ) (p : Priv D) : Prop :=
  p.n = n ∧ p.Good S k ∧ P.Loaded k u p.job

def domain (n : ℕ) (p : Priv D) : Set (Loc D.d) :=
  Metric.closedBall (reference l.j k p, 0) (scaleL n ^ (-0.905 * k.A))

structure Predicts (r Pwr : ℝ) : Prop where
  trail : PredictTrail r Pwr (P.Valid S k u) (domain l k) l.g
    (fun _ p => (P.run p).trail)
  core : Predict r Pwr 100 fun n p x y =>
    P.Valid S k u n p ∧ x ∈ domain l k n p ∧ y = readout (l.g n) (P.run p).core x
  laps : PredictD r fun n p z => P.Valid S k u n p ∧ z = (P.run p).laps
  long : PredictD r fun n p i => P.Valid S k u n p ∧ i = P.long p
  response : PredictA r Pwr fun n p x => P.Valid S k u n p ∧ x = (P.run p).response.V

structure Spec : Prop where
  short : ∀ᶠ j in (Job.ctx D).l, (P.ops j).length ≤ span k j.n / 16
  index : Index .nc (Job.ctx D) P.ops
  trace : ∀ᶠ p in (Priv.ctx S k).l, P.Loaded k u p.job → P.Trace l k u p
  predict : P.Predicts S l k u (k.lo 28500) (k.hi 28500)
  length : Runs .nc (Priv.ctx S k) (fun p => (P.run p).trail.len)

end ResetPlan

/-- Calibration contract. -/
def Calibration (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (l : Lab E), l.Good k → l.ref.2 = S.w.1 →
  ∀ u, ∃ P : ResetPlan E, P.Spec S l k u

def CalibrationTheorem : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec →
  ∀ᶠ k in hierarchy, Calibration E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

/-!
## Passing from strict through paths to nominal trails

A strict path is in prescribed coordinates, with no common bias added.
We lift it at the working scale, add the accumulated bias and use the
accuracy on the through slots to get a trail.

These statements are for use both in calibration (CE) and around it
(in tick analysis CF and terminal arms CK). Exact NC/rate access for prediction
is separate; see `Bridge.access`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge

open Filter NC Two Final

variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}

/-- Add the through biases while traversing a strict path. -/
def convert (l : Lab E) (fwd : Bool) (n : ℕ)
    (p : Macro.StrictPath E) : Trail d (Lab.Tag E) where
  len := p.len
  tag i := .inl (p.tag (bif fwd then i else p.len - (i + 1)))
  loc i := drift l fwd n i * (p.loc (bif fwd then i else p.len - i)).arr (l.s n)

def rect (u v : ℝ) : Set (Pairs d ℂ) :=
  {z | (∀ i, ‖z (.inl i)‖ ≤ u) ∧ ∀ i, ‖z (.inr i)‖ ≤ v}

def Anchor (k : Knobs) (n : ℕ) (u v : ℝ) (m : Lift d ℂ) : Prop :=
  m.Good ∧ ∀ z ∈ rect u v, ‖m.cot z‖ ≤ scaleL n ^ k.lo 30400

/-- Domain of offset applicability and bounds. -/
structure Window (k : Knobs) (n : ℕ) (p : Macro.StrictPath E) (u v : ℝ) : Prop where
  length : p.len ≤ scaleL n ^ k.lo 31400
  on : p.On (rect u v) p.len p.start p.stop
  anchor : Anchor k n u v p.start ∨ Anchor k n u v p.stop

/-- Trail estimates after precomposition by an analytic chart,
shrinking by a factor depending only on the lab and engine. -/
def Transfers (l : Lab E) (k : Knobs) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ (p : Macro.StrictPath E) (fwd : Bool) ⦃u v⦄, Window k n p u v →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (c : X → Loc d) (x : X) (r : ℝ),
      0 < r →
      ABound r (fun z => (c z).1 - l.ref) x (l.rad / 2) →
      ABound r (fun z => (c z).2.1) x u →
      ABound r (fun z => (c z).2.2) x v →
      (convert l fwd n p).On (l.track fwd n)
        c x (δ * r) (scaleL n ^ k.lo 30300) (scaleL n ^ (-k.thru))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
