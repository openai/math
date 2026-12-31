module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsACoupling
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.GDelta.Basic

/-!
# Almost sure coupling, and large exceptional sets, for the disk parameter
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory

/-- The parameter plane (sup norm and product Lebesgue measure). -/
abbrev Plane := Fin 2 → ℝ

/-- A property holds residually on `D`, and on a set there of full Hausdorff dimension.
Ambient residual restricted to `D`, equivalently relative residual since `D` is open. -/
def Broad (D : Set Plane) (p : Plane → Prop) : Prop :=
  (∀ᶠ y in residual Plane, y ∈ D → p y) ∧
  2 ≤ dimH {y | y ∈ D ∧ p y}

/-- Under each absolutely continuous law on the disk, a coupling with standard Brownian
motion such that the property holds almost surely. -/
def UnderArea (D : Set Plane) (p : Plane → WPath → Prop) : Prop :=
  ∀ μ : Measure Plane, IsProbabilityMeasure μ → (∀ᵐ y ∂μ, y ∈ D) →
    μ ≪ volume → Coupling μ p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
