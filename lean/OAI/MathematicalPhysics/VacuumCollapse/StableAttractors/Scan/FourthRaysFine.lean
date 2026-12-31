module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.Node
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fine paths for the actual metric

For some uses of ERays we need finer angular resolution than
`PReach`, and in any case want a ray path language not mentioning
the ideal layout. We allow an additive error budget on all coordinates
(including log frequency and even time). We require just continuity
and the integrated ray equations up to that error. With sufficiently small
budget in suitable metrics and chambers, they can be regularized to
C¹ approximate rays and analyzed by the coarse scanner.

These definitions are at ordinary finite resolution.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Set

/-- Ray vector field in the log chart (rate per coordinate time). -/
def rhs (g : X 4 → Mat 4) (x : Node) : X 4 × X 3 × ℝ :=
  let v := Ray.rhs g 0 x.t x.unit.z
  let a := Ray.rate g x.t x.unit.z
  (X.cons 1 v.1, v.2 - a • x.dir, a)

structure FinePath (g : X 4 → Mat 4) (D : Set (X 4)) (ε a b : ℝ)
    (z : ℝ → Node) : Prop where
  le : a ≤ b
  ok : ∀ t ∈ Icc a b, (z t).ok
  mem : ∀ t ∈ Icc a b, (z t).pt ∈ D
  cont : ContinuousOn z (Icc a b)
  rhs_cont : ContinuousOn (fun t => rhs g (z t)) (Icc a b)
  error : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
    ‖(z u).log - (z t).log - ∫ v in t..u, rhs g (z v)‖ ≤ ε

def Fine (g : X 4 → Mat 4) (D : Set (X 4)) (ε : ℝ) (x y : Node) : Prop :=
  ∃ a b z, FinePath g D ε a b z ∧ z a = x ∧ z b = y

/-- A classical approximate ray in ordinary time. No zone restriction.
Velocity data provided by its phase derivative, including one-sided
endpoint limits; use paths extended to neighborhoods of endpoints. -/
structure Approx (g : X 4 → Mat 4) (ε a b : ℝ) (z : ℝ → Ray.Phase 3) : Prop where
  le : a ≤ b
  freq : ∀ t ∈ Icc a b, 0 < Ray.freq (z t)
  diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ z t
  cont : ContinuousOn (deriv z) (Icc a b)
  base : ∀ t ∈ Icc a b, ‖(deriv z t - Ray.rhs g 0 t (z t)).1‖ ≤ ε
  momentum : ∀ t ∈ Icc a b, ‖(deriv z t - Ray.rhs g 0 t (z t)).2‖ ≤ ε * Ray.freq (z t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
