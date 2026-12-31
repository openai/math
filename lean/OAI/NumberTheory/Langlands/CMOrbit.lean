module

public import OAI.NumberTheory.Langlands.MaximalCM
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Orbits on embeddings, fixing the maximal CM field
-/

public section

namespace OAI.NumberTheory.Langlands

open IntermediateField InfiniteGalois

variable {Q : Type} [Field Q] [CharZero Q]

lemma fixingSubgroup_maximalCM_normal : (maximalCM Q).fixingSubgroup.Normal where
  conj_mem n hn g := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    intro x hx
    change g (n (g.symm x)) = x
    rw [hn (g.symm x) (map_mem_maximalCM g.symm.toRingEquiv.toRingHom hx), g.apply_symm_apply]

variable [IsGalois ℚ Q]

private lemma decompose (A B : IntermediateField ℚ Q) [A.fixingSubgroup.Normal]
    (g : Gal(Q/ℚ)) (h : ∀ x : Q, x ∈ A → x ∈ B → g x = x) :
    g ∈ A.fixingSubgroup ⊔ B.fixingSubgroup := by
  let H : ClosedSubgroup Gal(Q/ℚ) := ⟨A.fixingSubgroup ⊔ B.fixingSubgroup, by
    change IsClosed (SetLike.coe (A.fixingSubgroup ⊔ B.fixingSubgroup))
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.le_normalizer_of_normal)]
    exact ((InfiniteGalois.fixingSubgroup_isClosed A).isCompact.mul
      (InfiniteGalois.fixingSubgroup_isClosed B).isCompact).isClosed⟩
  have sub {C : IntermediateField ℚ Q} (h' : C.fixingSubgroup ≤ H.1) :
      fixedField H.1 ≤ C := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup C, mem_fixedField_iff]
    exact fun f hf => (mem_fixedField_iff _ _).mp hx f (h' hf)
  change g ∈ H.1
  rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => h x (sub le_sup_left hx) (sub le_sup_right hx)

variable {K : Type} [Field K] [CharZero K]

private lemma exists_gal_comp (σ τ : K →+* Q) :
    ∃ g : Gal(Q/ℚ), ∀ x, g (σ x) = τ x := by
  let := σ.toAlgebra
  refine ⟨AlgEquiv.ofBijective (τ.toRatAlgHom.liftNormal Q)
    (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
  exact τ.toRatAlgHom.liftNormal_commutes Q x

/-- Two embeddings agreeing on the maximal CM part differ by an automorphism fixing
the maximal CM part of the normal ambient field pointwise. -/
theorem exists_fixedCM_comp (σ τ : K →+* Q)
    (h : ∀ x ∈ maximalCM K, σ x = τ x) :
    ∃ g : Gal(Q/ℚ), (∀ x ∈ maximalCM Q, g x = x) ∧ ∀ x, g (σ x) = τ x := by
  obtain ⟨g, hg⟩ := exists_gal_comp σ τ
  have := fixingSubgroup_maximalCM_normal (Q := Q)
  let B := σ.toRatAlgHom.fieldRange
  have hg' := decompose (maximalCM Q) B g (by
    rintro _ hx ⟨x, rfl⟩
    exact (hg x).trans (h _ ((map_mem_maximalCM_iff σ).mp hx)).symm)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg'
  rw [IntermediateField.mem_fixingSubgroup_iff] at ha hb
  refine ⟨a, ha, fun x => ?_⟩
  rw [← hg, AlgEquiv.mul_apply, hb (σ x) ⟨x, rfl⟩]

end OAI.NumberTheory.Langlands
