module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolute summability and integrability estimates

API in `Sob.Mass`; a quantitative version along a gauge is in
`Sob.{MassGauge,IntegralDom}`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open MeasureTheory

/-- Absolute sum bound by all finite subsums. -/
def SumBd {ι E : Type*} [SeminormedAddCommGroup E]
    (f : ι → E) (r : ℝ) : Prop :=
  ∀ t : Finset ι, ∑ i ∈ t, ‖f i‖ ≤ r

/-- Integrability and bound on the integral of the norm. -/
structure Mass {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (r : ℝ) : Prop where
  int : Integrable f μ
  bound : ∫ x, ‖f x‖ ∂μ ≤ r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
