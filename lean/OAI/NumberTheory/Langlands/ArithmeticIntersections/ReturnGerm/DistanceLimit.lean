module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! # Existence of distance limits at a germ -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm

open Filter Topology

variable {R : Arith} {P : PrimePlaces R}
    (γ : ReturnGerm P) (A : R.Bundle) (b : ℝ)

theorem tendsto_directed (X Y : ℝ → A.Cut) :
    Tendsto (fun i => i.2.scaledGap (P.spDepth i.2.1 b A (X i.1))
      (P.spDepth i.2.1 b A (Y i.1))) γ.filter (𝓝 (γ.directed A b X Y)) := by
  apply γ.tendsto_lim_of_compact (K := Set.Icc 0 (max b 0 * A.rank)) isCompact_Icc
  apply Eventually.of_forall
  rintro ⟨n, q⟩
  rw [← q.scaledLen_depth]
  suffices ∀ U V : Sb (P.reduceDepth q.1 b A.obj), q.scaledGap U V ∈ _ from this _ _
  intro U V
  have h := (P.place q.1).isLocal_reduce (depthLo q.1 b) 0 A.obj
  have hp := (deltaPrime_positive q.1).le
  refine ⟨div_nonneg (q.evaluation.gap_nonneg h U V) hp,
    div_le_div_of_nonneg_right ((sub_le_self _ (q.evaluation.len_nonneg _)).trans ?_) hp⟩
  rw [q.evaluation.len_exact h U.short]
  exact le_add_of_nonneg_right (q.evaluation.len_nonneg _)


theorem tendsto_duration_distance (X Y : ℝ → A.Cut) :
    Tendsto (fun i => i.2.evaluation.dx (P.spDepth i.2.1 b A (X i.1))
      (P.spDepth i.2.1 b A (Y i.1)) / (b * deltaPrime i.2.1))
      γ.filter (𝓝 (γ.distance A b X Y / b)) := by
  refine (((γ.tendsto_directed A b X Y).add
    (γ.tendsto_directed A b Y X)).div_const _).congr fun i => ?_
  rw [PPoint.scaledGap, PPoint.scaledGap, ← add_div, div_div, mul_comm]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm
