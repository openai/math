module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Node analysis interface

See [V] L4.4-L6. Norms on radar or axis spacetime. `NoWitnessNear` is
a criterion for a local wave energy estimate near a node. The focus
parametrix (`Second.Lens`) proves this criterion holds. To apply it we argue by
contradiction and normalize bad local propagation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open MeasureTheory

variable {E : Type}

/-- A regularized capped spatial radius, as a function on spacetime. -/
def R (k : ℝ) (x : X 4) : ℝ :=
  let rr := ∑ i, (X.tail x i) ^ 2
  Real.sqrt ((rr + k⁻¹ ^ 2) / (1 + rr))

/-- Zero to the past, in the specified coordinates. -/
def RP [Zero E] (t : ℝ) (u : X 4 → E) : Prop := ∀ x, x 0 ≤ t → u x = 0

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bracket norm (measure corresponding to equal cost per radial scale). -/
def br (k : ℝ) (u : X 4 → E) : ℝ :=
  n2 fun x => (Real.sqrt (R k x) ^ 3)⁻¹ • u x

/-- Forcing norm. -/
def D (k : ℝ) (f : X 4 → E) : ℝ :=
  n2 fun x => Real.sqrt (R k x) • f x

/-- Displacement norm dual to forcing. -/
def Xn (k : ℝ) (u : X 4 → E) : ℝ :=
  n2 fun x => (Real.sqrt (R k x))⁻¹ • u x

/-- Weighted local energy norm. -/
def Z (k : ℝ) (u : X 4 → E) : ℝ :=
  br k u + ∑ i, Xn k (pd i u)

/-- Spacetime first-order norm. -/
def nH1 (u : X 4 → E) : ℝ :=
  n2 u + ∑ i, n2 (pd i u)

/-- The bad localization criterion that will be contradicted by the
focus parametrix. `φ` is a linear functional on arbitrary total fields.
Support is expressed by `localize` on all fields. It's bounded in
the forcing norm for continuous compact fields and large on some smooth compact retarded
one. It annihilates (to negligible error):
* wave outputs for smooth compact retarded fields of polynomial
  first-order norm;
* smooth compact retarded fields with sub-power costs through
  each finite order. -/
structure Witness (K : Scale) (P : ℋ ((X 4 → E) → X 4 → E))
    (t : ℝ) (s : Set (X 4)) (φ : ℋ ((X 4 → E) →ₗ[ℝ] ℝ)) : Prop where
  localize : Ev (∀ f g, Set.EqOn f g s → φ f = φ g)
  bound : Ev (∀ f, Continuous f → HasCompactSupport f → |φ f| ≤ D K.val f)
  attest : ∃ f : ℋ (X 4 → E), Ev (Cpt f) ∧ Ev (RP t f) ∧
    Ev (D K.val f ≤ 1) ∧ Ev (1 / 2 ≤ φ f)
  wave (u : ℋ (X 4 → E)) : Ev (Cpt u) → Ev (RP t u) →
    K.Modt (nH1 u) → K.Negl (φ (P u))
  tame (f : ℋ (X 4 → E)) : Ev (Cpt f) → Ev (RP t f) →
    (∀ w, ∀ x : ℋ (X 4), K.Bd 0 (pds w f x)) → K.Negl (φ f)

/-- Exclude witnesses on some fixed standard patch with any sufficiently
close standard lead. -/
def NoWitnessNear (K : Scale) (P : ℋ ((X 4 → E) → X 4 → E)) (x : X 4) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, x 0 - r < t → t < x 0 →
    ∀ φ : ℋ ((X 4 → E) →ₗ[ℝ] ℝ), ¬ Witness K P t (Metric.closedBall x r) φ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
