module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
open Equiv

variable {A B R : Type*} [CommRing R]

/-- Pair symbol satisfying Plücker. -/
@[expose] def Plucker (p : A → A → R) : Prop :=
  ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0

namespace Plucker

variable {p : A → A → R} {q : B → B → R}

private lemma six (h : Plucker p) (a b c x y z : A) :
    (p a x * p b y * p c z + p a y * p b z * p c x + p a z * p b x * p c y) +
    (p a y * p b x * p c z + p a z * p b y * p c x + p a x * p b z * p c y) = 0 := by
  have hc := h c x y z
  linear_combination
    (p c z) * h a b x y +
    (p c x) * h a b y z +
    (p c y) * h a b x z -
    (p a b) * hc

variable {ι : Type*} [DecidableEq ι]

private def sext (i j k : ι) (f : Perm ι → R) : R :=
  (f 1 + f (swap i j * swap j k) + f (swap j k * swap i j)) +
  (f (swap i j) + f (swap i k) + f (swap j k))

open Finset

variable [Fintype ι] {i j k : ι}

private lemma sext_prod (h : Plucker p) (x y : ι → A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sext i j k (fun σ => ∏ t, p (x t) (y (σ t))) = 0 := by
  let s : Finset ι := univ \ {i, j, k}
  have hi : i ∉ insert j (insert k s) := by simp [s, hij, hik]
  have hj : j ∉ insert k s := by simp [s, hjk]
  have hk : k ∉ s := by simp [s]
  have hu : univ = insert i (insert j (insert k s)) := by
    ext t
    simp only [s, mem_insert, mem_sdiff, mem_singleton, mem_univ, true_and, true_iff]
    tauto
  let r := ∏ t ∈ s, p (x t) (y t)
  have hf (σ : Perm ι) (hσ : ∀ t, t ≠ i → t ≠ j → t ≠ k → σ t = t) :
      ∏ t, p (x t) (y (σ t)) =
        (p (x i) (y (σ i)) * p (x j) (y (σ j)) * p (x k) (y (σ k))) * r := by
    have hrest : ∏ t ∈ s, p (x t) (y (σ t)) = r := by
      refine prod_congr rfl fun t ht => ?_
      simp [s] at ht
      rw [hσ t ht.1 ht.2.1 ht.2.2]
    rw [hu, prod_insert hi, prod_insert hj, prod_insert hk, hrest]
    simp only [mul_assoc]
  simp only [sext]
  rw [hf, hf, hf, hf, hf, hf]
  · simp only [Perm.one_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hij hik, swap_apply_of_ne_of_ne hik.symm hjk.symm,
      swap_apply_of_ne_of_ne hij.symm hjk, ← add_mul]
    rw [h.six, zero_mul]
  all_goals
    intro t hi hj hk
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, hi, hj, hk]

private noncomputable def D (p : A → A → R) (q : B → B → R)
    (x x' : ι → A) (y y' : ι → B) (σ : Perm ι) : R :=
  (Matrix.of (fun i j => p (x i) (x' (σ j)) * q (y i) (y' j))).det

variable (x x' : ι → A) (y y' : ι → B)

private lemma sext_D (h : Plucker p) (q : B → B → R)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sext i j k (D p q x x' y y') = 0 := by
  simp only [sext, D, Matrix.det_apply', Matrix.of_apply, prod_mul_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro σ _
  simp only [← mul_add, ← add_mul]
  have := sext_prod h (x ∘ σ) x' hij hik hjk
  simp only [sext, Function.comp_apply] at this
  rw [this, zero_mul, mul_zero]

private lemma D_transfer (p : A → A → R) (q : B → B → R) (σ : Perm ι) :
    D p q x x' y y' σ =
      ((Perm.sign σ : ℤ) : R) * D q p y y' x x' σ⁻¹ := by
  unfold D
  rw [← Matrix.det_permute']
  congr 1
  ext
  simp [mul_comm]

variable [IsAddTorsionFree R]

private lemma tri (hp : Plucker p) (hq : Plucker q)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D p q x x' y y' (swap i j) + D p q x x' y y' (swap i k) + D p q x x' y y' (swap j k) = 0 := by
  have h := sext_D x x' y y' hp q hij hik hjk
  have g := sext_D y y' x x' hq p hij hik hjk
  unfold sext at h g
  simp [D_transfer y y' x x' q p, Perm.sign_swap hij, Perm.sign_swap hik, Perm.sign_swap hjk] at g
  apply nsmul_right_injective (n := 2) (by decide)
  simp only [two_smul]
  linear_combination h - g

private lemma edge_zero (f : Fin 5 → Fin 5 → R)
    (h : ∀ i j k, i < j → j < k → f i j + f i k + f j k = 0) : f 0 1 = 0 := by
  apply nsmul_right_injective (n := 6) (by decide)
  simp only [smul_zero, nsmul_eq_mul]
  linear_combination
    2 * (h 0 1 2 (by decide) (by decide) + h 0 1 3 (by decide) (by decide) +
      h 0 1 4 (by decide) (by decide) + h 2 3 4 (by decide) (by decide)) -
    (h 0 2 3 (by decide) (by decide) + h 0 2 4 (by decide) (by decide) +
      h 0 3 4 (by decide) (by decide) + h 1 2 3 (by decide) (by decide) +
      h 1 2 4 (by decide) (by decide) + h 1 3 4 (by decide) (by decide))

/-- Five-by-five determinant under Plücker relations. -/
theorem det_five (hp : Plucker p) (hq : Plucker q)
    (hι : 5 ≤ Fintype.card ι) :
    (Matrix.of (fun i j => p (x i) (x' j) * q (y i) (y' j))).det = 0 := by
  obtain ⟨ι₀⟩ : Nonempty (Fin 5 ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa)
  let x'' := x' ∘ swap (ι₀ 0) (ι₀ 1)
  have h := edge_zero (R := R)
    (fun i j => D p q x x'' y y' (swap (ι₀ i) (ι₀ j)))
    (fun i j k hij hjk => tri x x'' y y' hp hq
      (ι₀.injective.ne hij.ne) (ι₀.injective.ne (hij.trans hjk).ne) (ι₀.injective.ne hjk.ne))
  simpa [D, x''] using h

end Plucker

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Plücker relation as an operator identity on `m`. -/
@[expose] def PluckerAt (m : M) (p : A → A → R) : Prop :=
  ∀ x y z w, (p x y * p z w + p x z * p y w + p x w * p y z) • m = 0

theorem PluckerAt.det_five [IsAddTorsionFree M]
    {m : M} {p : A → A → R} {q : B → B → R}
    (hp : PluckerAt m p) (hq : PluckerAt m q)
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    (x x' : ι → A) (y y' : ι → B) (hι : 5 ≤ Fintype.card ι) :
    (Matrix.of (fun i j => p (x i) (x' j) * q (y i) (y' j))).det • m = 0 := by
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M m)
  let π := Ideal.Quotient.mk I
  have h0 (r : R) : π r = 0 ↔ r • m = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans LinearMap.mem_ker
  have he (r s : R) : π r = π s ↔ r • m = s • m := by
    rw [← sub_eq_zero, ← map_sub, h0, sub_smul, sub_eq_zero]
  have ht : IsAddTorsionFree (R ⧸ I) := by
    constructor
    intro n hn x y h
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change n • π r = n • π s at h
    rw [← map_nsmul, ← map_nsmul, he, smul_assoc, smul_assoc] at h
    exact (he ..).mpr (nsmul_right_injective hn h)
  have hp' : Plucker (fun i j => π (p i j)) := by
    intro i j k l
    simpa only [map_add, map_mul] using (h0 _).mpr (hp i j k l)
  have hq' : Plucker (fun i j => π (q i j)) := by
    intro i j k l
    simpa only [map_add, map_mul] using (h0 _).mpr (hq i j k l)
  rw [← h0, RingHom.map_det, ← Plucker.det_five x x' y y' hp' hq' hι]
  apply congrArg Matrix.det
  ext i j
  exact map_mul π _ _

section Sparse

variable {ι : Type*} [DecidableEq ι]

private lemma off_diag (σ : Perm (Option ι)) (hσ : σ ∉ Set.range (swap none)) :
    ∃ i j, i ≠ j ∧ σ (some i) = some j := by
  by_contra! h
  let τ := swap none (σ.symm none)
  have eq (i : ι) : τ (some i) = σ (some i) := by
    cases hs : σ (some i) with
    | none =>
      have e : some i = σ.symm none := (σ.eq_symm_apply).mpr hs
      rw [e]
      exact swap_apply_right ..
    | some j =>
      have e : i = j := by_contradiction fun ne => h i j ne hs
      unfold τ
      rw [swap_apply_of_ne_of_ne (by simp) (by rw [Ne, σ.eq_symm_apply, hs]; simp), e]
  refine hσ ⟨σ.symm none, ?_⟩
  change τ = σ
  ext1 (_ | i)
  · obtain ⟨x, hx⟩ := σ.surjective (τ none)
    cases x with
    | none => exact hx.symm
    | some i =>
      have := τ.injective ((eq i).trans hx)
      contradiction
  · exact eq _

open Finset

/-- For the Casimir application: isolate surviving terms when the determinant is
sparse under a functional. -/
theorem diag_eq_sum_of_det
    {S : Type*} [AddCommGroup S] [Fintype ι]
    (m : Matrix (Option ι) (Option ι) R)
    (f : R →+ S)
    (hd : f m.det = 0)
    (hs : ∀ (σ : Perm (Option ι)) (i j : ι), i ≠ j → σ (some i) = some j →
      f (∏ k, m (σ k) k) = 0) :
    f (m none none * ∏ k : ι, m (some k) (some k)) =
      ∑ i : ι, f ((m (some i) none * m none (some i)) *
        ∏ k ∈ univ.erase i, m (some k) (some k)) := by
  let g := fun σ : Perm (Option ι) => f ((Perm.sign σ) • ∏ k, m (σ k) k)
  have hz : ∑ i, g (swap none i) = 0 := by
    rw [← hd, Matrix.det_apply, map_sum]
    refine Fintype.sum_of_injective (swap none) ?_ _ g ?_ (fun _ => rfl)
    · intro i j h
      simpa using DFunLike.congr_fun h none
    · intro σ hσ
      obtain ⟨i, j, ne, eq⟩ := off_diag σ hσ
      dsimp only [g]
      rw [Units.smul_def, map_zsmul, hs σ i j ne eq, smul_zero]
  rw [Fintype.sum_option] at hz
  have hdiag : g (swap none none) =
      f (m none none * ∏ k : ι, m (some k) (some k)) := by
    simp [g, Fintype.prod_option]
  rw [← hdiag, eq_neg_of_add_eq_zero_left hz, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [Perm.sign_swap (by simp), Fintype.prod_option,
    ← univ.mul_prod_erase _ (mem_univ i), swap_apply_left, swap_apply_right, ← mul_assoc]
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg, neg_neg]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  rw [swap_apply_of_ne_of_ne (by simp) (by simpa using (mem_erase.mp hk).1)]

end Sparse
end OAI.NumberTheory.BSD.RADCOM.Eul
