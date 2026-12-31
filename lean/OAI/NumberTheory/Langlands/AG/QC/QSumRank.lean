module

public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.Bund

/-!
# Rank of a sum
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k} {ι : Type} {M : ι → QC X}

lemma IsBundle.qsum [Finite ι] (h : ∀ i, (M i).IsBundle) : (qsum M).IsBundle := by
  intro A x
  have := fun i => (h i x).projective
  have := fun i => (h i x).finite
  change FiniteProjective A (∀ i, (M i).obj x)
  classical
  let := Fintype.ofFinite ι
  exact ⟨inferInstance, Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype _ _ _)⟩

lemma HasRank.qsum [Fintype ι] {n : ι → ℕ} (h : ∀ i, (M i).HasRank (n i)) :
    (qsum M).HasRank (∑ i, n i) := by
  intro A x
  refine ⟨IsBundle.qsum (fun i => (h i).isBundle) x, fun p => ?_⟩
  have := fun i => (h i x).projective
  have := fun i => (h i x).finite
  change Module.rankAtStalk (∀ i, (M i).obj x) p = _
  rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun i _ => (h i x).rank p)

end QC
end OAI.NumberTheory.Langlands.AG
