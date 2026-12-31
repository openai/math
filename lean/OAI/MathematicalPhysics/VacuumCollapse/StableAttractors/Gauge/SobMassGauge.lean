module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Absolute summability and integrability in a gauge
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false
open MeasureTheory

/-- Absolute sum estimate. -/
structure SumDom {ι E : Type*} [SeminormedAddCommGroup E]
    (G : Gauge) (f : ℋ (ι → E)) (r : ℋ ℝ) : Prop where
  abs : Ev (Summable fun i => ‖f i‖)
  bound : G.Dom (∑' i, ‖f i‖) r

/-- Absolute integral estimate. -/
structure MassDom {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (G : Gauge) (μ : ℋ (Measure α)) (f : ℋ (α → E)) (r : ℋ ℝ) : Prop where
  int : Ev (Integrable f μ)
  bound : G.Dom (∫ x, ‖f x‖ ∂μ) r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
