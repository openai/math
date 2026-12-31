module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import OAI.Analysis.Langlands.SemilinearGramIsometry
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Anti-linear involutive isometries -/

namespace OAI.Analysis.Langlands

open scoped ComplexConjugate

public lemma anti_inner_map_map {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (f : E →ₛₗᵢ[starRingEnd 𝕜] F) (x y : E) :
    inner 𝕜 (f x) (f y) = conj (inner 𝕜 x y) := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp [← f.norm_map, map_smulₛₗ, map_ofNat, ← sub_eq_add_neg]
  ring

public lemma exists_conjugation (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ∃ f : E →ₛₗᵢ[starRingEnd 𝕜] E, Function.Involutive f := by
  classical
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  obtain ⟨f, hf⟩ := exists_semilinear_isometry_of_gram (starRingEnd 𝕜) (fun _ => rfl)
    hd (y := b) (by simp [orthonormal_iff_ite.mp b.orthonormal])
  have : (f.comp f).toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨_, rfl⟩
    simp [hf]
  exact ⟨f, fun x => DFunLike.congr_fun this x⟩

end OAI.Analysis.Langlands
