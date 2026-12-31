module

public import OAI.Combinatorics.Langlands.ScalesGap
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Continuity from gap scaling
-/

public section

namespace OAI.Combinatorics.Langlands.ScalesGap

open NumberTheory.Langlands

variable {α β : Type*} [Lattice α] [Ranked α] [MetricSpace α] [RankMetric α]
  [Lattice β] [Ranked β] [MetricSpace β] [RankMetric β]
  {s : ℝ} {f : α → β} (hf : ScalesGap s f)

include hf

theorem map_dist (x y : α) : dist (f x) (f y) = dist x y * s := by
  rw [dist_eq_rdist, dist_eq_rdist, hf.map_rdist]

theorem uniformContinuous : UniformContinuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|s|, abs_nonneg _⟩) fun x y => ?_).uniformContinuous
  rw [hf.map_dist, mul_comm (dist x y)]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg

theorem continuous : Continuous f := hf.uniformContinuous.continuous

end OAI.Combinatorics.Langlands.ScalesGap
