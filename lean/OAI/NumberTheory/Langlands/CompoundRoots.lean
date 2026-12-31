module

public import OAI.NumberTheory.Langlands.CompoundMatrices
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Spectrum of compound of triangular matrix
-/

@[expose] public section

open Polynomial

variable {ι : Type*} [Fintype ι] {n : ℕ} {R : Type*}

open Finset in
lemma OAI.NumberTheory.Langlands.Extensions.Multiset.powersetCard_univ_map [DecidableEq ι] (f : ι → R) :
    (univ.val.map f).powersetCard n =
      univ.val.map (fun s : Set.powersetCard ι n ↦ s.val.val.map f) := by
  let e : Set.powersetCard ι n ↪ Finset ι := ⟨Subtype.val, Subtype.val_injective⟩
  have : (univ : Finset ι).powersetCard n = univ.map e := by
    ext s
    rw [Finset.mem_powersetCard, and_iff_right (subset_univ _), Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨s, h⟩, mem_univ _, rfl⟩, by rintro ⟨s, -, rfl⟩; exact s.prop⟩
  rw [Multiset.powersetCard_map, ← map_val_val_powersetCard, this, map_val, Multiset.map_map, Multiset.map_map]
  rfl

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix
open Langlands Langlands.Extensions

open Set Set.powersetCard

variable [CommRing R]
section

variable [DecidableEq ι]

lemma det_of_strict (A : Matrix ι ι R) (r : ι → ℕ)
    (h : ∀ ⦃i j⦄, i ≠ j → A i j ≠ 0 → r i < r j) :
    A.det = ∏ i, A i i := by
  rw [det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    suffices ∏ i, A (σ i) i = 0 by rw [this, smul_zero]
    by_contra hp
    have hn (i) : A (σ i) i ≠ 0 := fun hz ↦ hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! he
      exact hσ (Equiv.ext he)
    refine (Equiv.sum_comp σ r).not_lt <| Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, h hi (hn i)⟩
    intro j _
    by_cases he : σ j = j
    · rw [he]
    · exact (h he (hn j)).le
  · simp

lemma charpoly_of_strict (A : Matrix ι ι R) (r : ι → ℕ)
    (h : ∀ ⦃i j⦄, i ≠ j → A i j ≠ 0 → r i < r j) :
    A.charpoly = ∏ i, (X - C (A i i)) := by
  rw [charpoly, det_of_strict _ r]
  · simp
  · intro i j hij hn
    exact h hij fun he ↦ hn <| by simp [hij, he]

lemma charpoly_roots_of_diag [IsDomain R] (A : Matrix ι ι R)
    (h : A.charpoly = ∏ i, (X - C (A i i))) :
    A.charpoly.roots = Finset.univ.val.map (fun i ↦ A i i) := by
  rw [h, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i ↦ A i i)), Multiset.map_map]
  rfl

end
variable [LinearOrder ι]

omit [Fintype ι] in
lemma compound_diag_of_upperTriangular (A : Matrix ι ι R) (h : A.BlockTriangular id)
    (s : powersetCard ι n) :
    A.compound n s s = ∏ i ∈ s.val, A i i := by
  let e := ofFinEmbEquiv.symm s
  rw [compound_apply, det_of_isUpperTriangular]
  · have he (i) : i ∈ s.val ↔ ∃ a, e a = i :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem s i).symm
    refine Finset.prod_bij (fun a _ ↦ e a) (fun a _ ↦ (he _).mpr ⟨a, rfl⟩)
      (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨a, rfl⟩ := (he _).mp hi
    exact ⟨a, Finset.mem_univ _, rfl⟩
  · exact fun _ _ hlt ↦ h (e.strictMono hlt)

lemma charpoly_compound_of_upperTriangular (n : ℕ) (A : Matrix ι ι R)
    (h : A.BlockTriangular id) :
    (A.compound n).charpoly =
      ∏ s : powersetCard ι n, (X - C (A.compound n s s)) := by
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let f (s : powersetCard ι n) := ofFinEmbEquiv.symm s
  let r s i := (e (f s i)).val
  apply charpoly_of_strict _ (fun s ↦ ∑ i, r s i)
  intro s t hne hn
  rw [compound_apply, det_apply] at hn
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hle (i) : f s (σ i) ≤ f t i := by
    by_contra! hlt
    apply hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    exact h hlt
  obtain ⟨j, hs, ht⟩ := (exists_mem_notMem_iff_ne s t).mp hne
  obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hs
  obtain ⟨i, rfl⟩ := σ.surjective i
  rw [← Equiv.sum_comp σ (r s)]
  refine Finset.sum_lt_sum (fun i _ ↦ Fin.le_def.mp (e.monotone (hle i))) ?_
  refine ⟨i, Finset.mem_univ _, Fin.lt_def.mp <| e.strictMono <| (hle i).lt_of_ne ?_⟩
  exact fun he ↦ ht <| (mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨i, he.symm⟩

lemma roots_compound_of_upperTriangular [IsDomain R] (n : ℕ) (A : Matrix ι ι R)
    (h : A.BlockTriangular id) :
    (A.compound n).charpoly.roots = (A.charpoly.roots.powersetCard n).map Multiset.prod := by
  rw [charpoly_roots_of_diag _ (charpoly_compound_of_upperTriangular n A h),
    charpoly_roots_of_diag _ (charpoly_of_isUpperTriangular A h),
    Multiset.powersetCard_univ_map, Multiset.map_map]
  congr 1
  exact funext (compound_diag_of_upperTriangular A h)

end OAI.NumberTheory.Langlands.Matrix
