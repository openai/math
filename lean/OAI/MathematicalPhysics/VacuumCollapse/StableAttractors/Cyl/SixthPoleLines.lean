module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoles
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Slow lines in the north generator

Data for building marks from generator dynamics in angle coordinates
(`PoleTransfer`). First find the north pole. Then find two invariant
tangent lines over it (`HasLines`; sufficient shape provided by the
axial data of the frozen model). These give the slow modes. Measure
the four rates by additive increments `step`.

Also comparison data (`HorFreeze`, etc.) for poles and rates on
slowly varying cycles; `Rate` can compare with variable bounds
through a primitive (`DriftMean`, `DriftFreeze`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- Spin increment along a segment (screen chart). -/
def spinInc (g : GField) (a b : ℝ) (z : Phase 3) : ℝ :=
  ∫ t in a..b, spin g t (dflow g a t z)

/-- Spin comparison needed for slowly modulated stations (V C8).
Tested only on segments limiting on the source. -/
def SpinCmp (g : ℋ GField) (center : ℋ ℝ) (g₀ : GField) (N : Orbit) : Prop :=
  ∀ {a b : ℋ ℝ} {a₀ b₀ : ℝ} {z : ℋ (Phase 3)},
    Cv (a-center) a₀ → Cv (b-center) b₀ → Cv z (dir (N.p a₀)) →
    Ev (freq z = 1) → Ev (Segment g a b z (tube 1)) →
    Cv (spinInc g a b z) (spinInc g₀ a₀ b₀ (dir (N.p a₀)))

/-- Chart on angular tangent quotient at θ: project along θ onto last
two coordinates. We only use this near the +1 axis. -/
def slopeCoord (θ v : X 3) : X 2 :=
  X.tail v - (v 0 / θ 0) • X.tail θ

/-- Linearized flow along pole in these quotient coordinates. -/
def jacobi (g : GField) (h : Horizon) (N : Orbit) (t u : ℝ) (y : X 2) : X 2 :=
  slopeCoord (N.ang u)
    (fderiv ℝ (horFlow .inner g h t u) (N.ang t) (X.cons 0 y))

/-- Oriented lines in the tangent quotient over a source generator. -/
abbrev Lines := Fin 2 → ℝ → X 2

def stretch (g : GField) (h : Horizon) (N : Orbit) (W : Lines)
    (t u : ℝ) (i : Fin 2) : ℝ :=
  jacobi g h N t u (W i t) i

/-- Projection of an angular tangent onto the last two Cartesian
directions, via horizon embedding. -/
def shadow (h : Horizon) (N : Orbit) (t : ℝ) (y : X 2) : X 2 :=
  X.tail (fderiv ℝ (horPos h t) (N.ang t) (X.cons 0 y))

/-- Two invariant lines along the angular pole trajectory, with
control of location and projections in angles and Cartesian position. -/
structure HasLines (g : GField) (L : ℝ) (h : Horizon) (N : Orbit)
    (W : Lines) : Prop where
  focused : ∀ t, ‖(N.p t).1 - focus‖ < 0.01
  neg : ∀ t, (N.p t).2 0 < 0
  norm : ∀ i t, W i t i = 1
  slope : ∀ (i j : Fin 2), j ≠ i → ∀ t, |W i t j| < 0.1
  periodic : ∀ i, Function.Periodic (W i) L
  invariant : ∀ i t u, jacobi g h N t u (W i t) =
    stretch g h N W t u i • W i u
  pos : ∀ i t u, 0 < stretch g h N W t u i
  shadow : ∀ (i j : Fin 2), j ≠ i → ∀ t,
    |shadow h N t (W i t) j| < 0.1 * shadow h N t (W i t) i

/-- Frozen (CSS) lines input for transfer. -/
structure Axial (g : GField) (h : Horizon) (N : Orbit)
    (w : Fin 2 → X 2) (b : X 2) : Prop where
  axis : ∀ t, N.ang t = X.cons 1 0
  focused : ∀ t, ‖(N.p t).1 - focus‖ < 0.01
  norm : ∀ i, w i i = 1
  slope : ∀ (i j : Fin 2), j ≠ i → |w i j| < 0.1
  gap : b 0 < b 1
  jacobi : ∀ i t u, jacobi g h N t u (w i) =
    Real.exp (b i * (u-t)) • w i

/-- Increment of minus log frequency. -/
def red (g : GField) (N : Orbit) (t u : ℝ) : ℝ :=
  -Real.log (factor g t u (dir (N.p t)))

/-- Additive increments measuring the four marked rates. -/
def step (g : GField) (h : Horizon) (N : Orbit) (W : Lines)
    (t u : ℝ) : Rates :=
  ![red g N t u, Real.log (stretch g h N W t u 0),
    Real.log (stretch g h N W t u 1), spinInc g t u (dir (N.p t))]

def meanRates (g : GField) (L : ℝ) (h : Horizon) (N : Orbit) (W : Lines) : Rates :=
  L⁻¹ • step g h N W 0 L

/-- A periodic horizon, without dynamics hypotheses. -/
structure HorCycle (s : Side) (g : GField) (L : ℝ) (h : Horizon) : Prop where
  pos : 0 < L
  good : GoodSide 10 s g
  horizon : IsHorizon 10 s g Set.univ h
  periodic : Periodic g L
  horPeriodic : Periodic h L

/-- Comparisons used for rate and pole dynamics, after obtaining the horizon. -/
structure HorFreeze (s : Side) (g : ℋ GField) (h : ℋ Horizon) (center : ℋ ℝ)
    (g₀ : GField) (L₀ : ℝ) (h₀ : Horizon) : Prop where
  cycle : HorCycle s g₀ L₀ h₀
  rays : RayCmp g center g₀
  trace : ∃ c : ℋ Corr, HorTrace s g h c center g₀ h₀

def RefPole (n : ℋ (ℝ → X 3)) (center : ℋ ℝ) (N : Orbit) : Prop :=
  ∀ {t : ℋ ℝ} {t₀}, Cv (t-center) t₀ → Cv (n t) (N.ang t₀)

/-- Primitive with bounded discrepancy from a linear function. -/
def DriftMean (μ : ℝ) (F : ℝ → ℝ) :=
  ∃ B : ℝ, ∀ t : ℝ, |F t - μ*t| ≤ B

def DriftFreeze (F : ℋ (ℝ → ℝ)) (c : ℋ ℝ) (μ : ℝ) :=
  ∀ {t : ℋ ℝ} {a}, Cv (t-c) a → Cv (F t - F c) (μ*a)

/-- The analogue of HorGrowth on a pole trajectory. -/
def PoleGrowth (g : GField) (h : Horizon) (N : Orbit) (μ : ℝ) :=
  ∃ μ' < μ, ∃ B : ℝ, ∀ t u : ℝ,
    ‖fderiv ℝ (horFlow .inner g h t u) (N.ang t)‖ ≤ B * Real.exp (μ' * |u-t|)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
