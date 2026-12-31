module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow

/-!
# Horizon geometry in one cylinder (V B2–3)

A `Horizon` gives a radial graph in spacetime; we use a radially constant
extension so that it can be manipulated like other spacetime functions on
regions `rad > 0`. `IsHorizon` asserts (on the given interval) regularity,
location, nullness and orientation for a regular background metric with
future convention `dtCov`; **not** bunching/dynamics hypotheses
or periodicity.

For both interior and exterior, the gap is positive on the rim side,
negative on the center side. We use a sign convention such that:
* `s.sign = -1` in the interior and `s.sign = 1` in the exterior;
* timelike curves crossing such a null horizon in direction `s.sign`
  (+1 for future-pointing) go from positive to negative gap;
* the generator directions are to be normally attracting in that direction.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

def Side.sign : Side → ℝ
  | .inner => -1
  | .outer => 1

/-- A function to be used as a graph radius, depending only on time and angle. -/
abbrev Horizon := X 4 → ℝ

/-- Signed radial gap, positive on rim side, zero on the horizon. May be
discontinuous at zero radius. -/
def gap (h : Horizon) (x : X 4) : ℝ := rad x - h x

/-- Conormal on the horizon; not normalized. Future-pointing after raising
(by condition `IsHorizon.null`, which also gives nullness). -/
def normal (s : Side) (h : Horizon) (x : X 4) : X 4 :=
  s.sign • fun i => pd i (gap h) x

/-- Horizon as in V B2, except dynamical criteria and period. The radial
extension (with value 0.25 at the spatial origin) is part of our formal
convention, not geometric data in V. -/
structure IsHorizon (k : ℕ∞) (s : Side) (g : GField) (I : Set ℝ) (h : Horizon) : Prop where
  radial (x : X 4) : h x = h (X.cons (x 0) (ang (X.tail x)))
  axis (t : ℝ) : h (X.cons t 0) = 0.25
  reg (x : X 4) : x 0 ∈ I → 0 < rad x → CAt k h x
  range (x : X 4) : x 0 ∈ I → h x ∈ Set.Ioo 0.24 0.26
  null (x : X 4) : x 0 ∈ I → gap h x = 0 →
    Lightlike (g x) dtCov ((g x).inv.mv (normal s h x))

/-- Position on a horizon section (parameter is angle; domain off zero). -/
def horPos (h : Horizon) (t : ℝ) (θ : X 3) : X 3 :=
  h (X.cons t θ) • ang θ

/-- Lift to ray space by generator directions. -/
def horLift (s : Side) (h : Horizon) (t : ℝ) (θ : X 3) : Ray.Phase 3 :=
  let y := horPos h t θ
  (y, ang (X.tail (normal s h (X.cons t y))))

/-- Generator flow on angles (domain off zero). -/
def horFlow (s : Side) (g : GField) (h : Horizon) (t u : ℝ) (θ : X 3) : X 3 :=
  ang (Ray.dflow g t u (horLift s h t θ)).1

/-- Strict tangent growth rate, measured on angles. Both directions of time. -/
def HorGrowth (s : Side) (g : GField) (h : Horizon) (μ : ℝ) : Prop :=
  ∃ μ' < μ, ∃ C > 0, ∀ t u : ℝ, ∀ θ ∈ shell 3,
    ‖fderiv ℝ (horFlow s g h t u) θ‖ ≤ C * Real.exp (μ' * |u - t|)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
