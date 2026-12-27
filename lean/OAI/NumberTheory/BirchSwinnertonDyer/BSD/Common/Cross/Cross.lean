module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cross
open Finset

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private lemma pick (M : Matrix ι ι K) (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∏ j, M (σ j) j ≠ 0 := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,-,h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,(mul_ne_zero_iff.mp h).2⟩

lemma det (A B : Finset ι) (r : ι → K) (M D : Matrix ι ι K)
    (hm : M.det ≠ 0) (hd : D.det ≠ 0)
    (hm₀ : ∀ i j, i ∉ A → j ∈ B → M i j = 0)
    (hd₀ : ∀ i j, i ∈ A → j ∉ B → D i j = 0)
    (e : ∀ i j, (i ∈ A ↔ j ∈ B) → M i j = r j * D i j) :
    M.det = (∏ j, r j) * D.det := by
  have sub (σ : Equiv.Perm ι) (h : ∏ j, M (σ j) j ≠ 0) :
      B ⊆ A.map σ.symm.toEmbedding :=
    fun j hj => mem_map_equiv.mpr (by
      by_contra hn
      exact prod_ne_zero_iff.mp h j (mem_univ _) (hm₀ _ _ hn hj))
  have sup (σ : Equiv.Perm ι) (h : ∏ j, D (σ j) j ≠ 0) :
      A.map σ.symm.toEmbedding ⊆ B := by
    intro j hj
    by_contra hn
    exact prod_ne_zero_iff.mp h j (mem_univ _) (hd₀ _ _ (mem_map_equiv.mp hj) hn)
  have ba : #B ≤ #A := by
    obtain ⟨σ,hσ⟩ := pick M hm
    simpa using card_le_card (sub σ hσ)
  have ab : #A ≤ #B := by
    obtain ⟨σ,hσ⟩ := pick D hd
    simpa using card_le_card (sup σ hσ)
  rw [Matrix.det_apply', Matrix.det_apply', mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [mul_left_comm (∏ j, r j)]
  congr 1
  by_cases h : A.map σ.symm.toEmbedding = B
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => e _ _ (by rw [← h, mem_map_equiv]; rfl)
  have m0 : ∏ j, M (σ j) j = 0 := by
    by_contra ne
    exact Ne.symm h (eq_of_subset_of_card_le (sub σ ne) (by rwa [card_map]))
  have d0 : ∏ j, D (σ j) j = 0 := by
    by_contra ne
    exact h (eq_of_subset_of_card_le (sup σ ne) (by rwa [card_map]))
  rw [m0, d0, mul_zero]

lemma det_sq (P Q : ι → Prop) (ε : K) (hε : ε^2 = 1) (M D : Matrix ι ι K)
    (hm : M.det ≠ 0) (hd : D.det ≠ 0)
    (hm₀ : ∀ i j, P i → Q j → M i j = 0)
    (hd₀ : ∀ i j, ¬P i → ¬Q j → D i j = 0)
    (e : ∀ i j, P i → ¬Q j → M i j = ε * D i j)
    (e' : ∀ i j, ¬P i → Q j → M i j = -ε * D i j) :
    M.det^2 = D.det^2 := by
  classical
  let r (j) := if Q j then -ε else ε
  have one j : r j ^ 2 = 1 := by unfold r; split <;> simp [hε]
  rw [det {i | ¬P i} {j | Q j} r M D hm hd]
  · rw [mul_pow, ← prod_pow]
    simp [one]
  · simpa using hm₀
  · simpa using hd₀
  · intro i j hij
    simp at hij
    unfold r
    split
    · exact e' i j (hij.mpr ‹_›) ‹_›
    · exact e i j (by tauto) ‹_›

open Module

lemma nonzero {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (d : Basis ι K V) (e : Basis ι K W) (P : V →ₗ[K] W →ₗ[K] K)
    (h : ∀ y, (∀ x, P x y = 0) → y = 0) :
    (Matrix.of fun i j => P (d i) (e j)).det ≠ 0 := by
  let A := Matrix.of fun i j => P (d i) (e j)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let w := e.equivFun.symm (u-v)
  have hw : P.flip w = 0 := by
    apply d.ext
    intro i
    change P _ _ = 0
    rw [show w = _ from e.equivFun_symm_apply _, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm ((u-v) _)]
    change (A.mulVec (u-v)) i = 0
    rw [Matrix.mulVec_sub, show A.mulVec u = _ from huv, sub_self]
    rfl
  exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp
    (h w fun x => DFunLike.congr_fun hw x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cross
