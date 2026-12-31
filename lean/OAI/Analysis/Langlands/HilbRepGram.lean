module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Gram isometry lemma
-/

public section

namespace OAI.Analysis.Langlands

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]
  {ι : Type*}

/-- Extend an isometry given on a spanning family. -/
lemma extend_gram (f : ι → E) (g : ι → F)
    (hf : Dense (Submodule.span 𝕜 (Set.range f) : Set E))
    (h : ∀ i j, ⟪f i, f j⟫_𝕜 = ⟪g i, g j⟫_𝕜) :
    ∃ T : E →ₗᵢ[𝕜] F, ∀ i, T (f i) = g i := by
  let p := Finsupp.linearCombination 𝕜 f
  let q := Finsupp.linearCombination 𝕜 g
  have hd : DenseRange p := by
    rwa [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  have hn (x) : ‖p x‖ = ‖q x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) (q x)]
    simp only [p, q, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  let T := q.extendOfNorm p
  have ht (x) : T (p x) = q x :=
    LinearMap.extendOfNorm_eq hd ⟨1, fun y => by rw [hn, one_mul]⟩ x
  have hu (x) : ‖T x‖ = ‖x‖ := by
    refine hd.induction_on x (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro y
    rw [ht, hn]
  exact ⟨⟨T.toLinearMap, hu⟩, fun i => show T (f i) = g i by
    simpa [p, q] using ht (Finsupp.single i 1)⟩

end OAI.Analysis.Langlands
