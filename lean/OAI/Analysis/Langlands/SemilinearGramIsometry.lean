module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Extending equality of Gram matrices to a semilinear isometry -/

namespace OAI.Analysis.Langlands

open scoped ComplexConjugate

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

public lemma exists_semilinear_isometry_of_gram (σ : 𝕜 →+* 𝕜) [RingHomIsometric σ]
    (hσ : ∀ c, σ (conj c) = conj (σ c))
    [CompleteSpace F] {x : ι → E} {y : ι → F}
    (hx : Dense (Submodule.span 𝕜 (Set.range x) : Set E))
    (h : ∀ i j, inner 𝕜 (y i) (y j) = σ (inner 𝕜 (x i) (x j))) :
    ∃ f : E →ₛₗᵢ[σ] F, ∀ i, f (x i) = y i := by
  let s : 𝕜 →ₛₗ[σ] 𝕜 := ⟨⟨_, map_add σ⟩, map_mul σ⟩
  let X := Finsupp.linearCombination 𝕜 x
  have hd : DenseRange X := by
    change Dense (X.range : Set E)
    rwa [Finsupp.range_linearCombination]
  let Y : (ι →₀ 𝕜) →ₛₗ[σ] F :=
    (Finsupp.linearCombination 𝕜 y).comp (Finsupp.mapRange.linearMap s)
  have hY (i : ι) (c : 𝕜) : Y (Finsupp.single i c) = σ c • y i := by
    simp [Y, s]
  have hp (a b) : inner 𝕜 (Y a) (Y b) = σ (inner 𝕜 (X a) (X b)) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [inner_add_left, ha, hb]
    | single =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add _ _ ha hb => simp [inner_add_right, ha, hb]
      | single => simp [hY, X, inner_smul_left, inner_smul_right, h, hσ]
  have hn (a) : ‖Y a‖ = ‖X a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he := congrArg norm (hp a a)
    rw [RingHomIsometric.norm_map] at he
    simpa [inner_self_eq_norm_sq_to_K] using he
  let T := Y.extendOfNorm X
  have hT a : T (X a) = Y a :=
    LinearMap.extendOfNorm_eq hd ⟨1, fun _ => by rw [hn, one_mul]⟩ _
  refine ⟨⟨T.toLinearMap, ?_⟩, fun i => ?_⟩
  · intro e
    change ‖T e‖ = ‖e‖
    refine hd.induction_on e (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro a
    rw [hT, hn]
  · change T (x i) = _
    simpa [X, hY] using hT (Finsupp.single i 1)

end OAI.Analysis.Langlands
