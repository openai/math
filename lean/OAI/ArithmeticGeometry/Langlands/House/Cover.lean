module

public import Mathlib.NumberTheory.NumberField.House
import OAI.Analysis.Langlands.VectorNet

/-!
# Covering in house balls
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.House

open Analysis.Langlands

open NumberField Module

variable {E : Type*} [Field E] [NumberField E]

open scoped Classical in
lemma norm_mixedEmbedding (x : E) : ‖mixedEmbedding E x‖ = house x := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, house]
  simp_rw [mixedEmbedding.normAtPlace_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun w _ => ?_)
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house ..
  rw [canonicalEmbedding.norm_le_iff]
  intro σ
  exact Finset.le_sup' (fun w : InfinitePlace E => w x) (Finset.mem_univ (InfinitePlace.mk σ))

lemma exists_net (E : Type*) [Field E] [NumberField E] (a k : ℝ)
    (ha : 0 < a) (hk : 0 ≤ k) :
    ∃ s : Finset (𝓞 E),
      (∀ x ∈ s, house (x : E) ≤ k * a) ∧
      (s.card : ℝ) ≤ (1 + 2 * k) ^ finrank ℚ E ∧
      ∀ x : 𝓞 E, house (x : E) ≤ k * a → ∃ y ∈ s, house ((x : E) - y) < a := by
  classical
  simpa only [dist_eq_norm_sub, ← map_sub, norm_mixedEmbedding, mixedEmbedding.finrank] using
    VectorNet.exists_net (fun x : 𝓞 E => mixedEmbedding E x) a k ha hk

end OAI.ArithmeticGeometry.Langlands.House
