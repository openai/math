module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuity of the integral as a map on continuous maps
-/

public section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma integrable_continuousMap (f : C(X, E)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [NormedSpace ℝ E]

lemma continuous_integral_continuousMap :
    Continuous (fun f : C(X, E) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K := (μ Set.univ).toNNReal)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm_sub, dist_eq_norm_sub,
    ← integral_sub (integrable_continuousMap μ f) (integrable_continuousMap μ g), mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (f - g).norm_coe_le_norm)

end OAI.MeasureTheory.Langlands
