module

public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
import OAI.NumberTheory.BSD.C04.B.Complete.JetGauss
import OAI.NumberTheory.BSD.C04.B.Complete.BoundedFactor

/-!
# Finite jet calculations: proof of JetLocalAPI
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Matrix

namespace OAI.NumberTheory.BSD.AG
namespace JetGauss

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)

/-- Test vectors giving triangular reduction imply dual lower bound. -/
private lemma triangular {m k : Type} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) (d : m → ℕ)
    (h : ∀ i, ∃ y, (∀ j, ‖e (y j)‖ ≤ 1) ∧
      (∀ j, ‖e ((A *ᵥ y) j)‖ ≤ 1) ∧ (A *ᵥ y) i = 1 ∧
      ∀ j, i ≠ j → d j ≤ d i → (A *ᵥ y) j = 0)
    (x : m → ℂ) (b : ℝ) (hb : 0 ≤ b) (hx : ∀ j, ‖e ((Aᵀ *ᵥ x) j)‖ ≤ b) :
    ∀ i, ‖e (x i)‖ ≤ b := by
  classical
  by_contra! bad
  obtain ⟨i,hi,hm⟩ := Set.exists_max_image {i | b < ‖e (x i)‖} d (Set.toFinite _) bad
  change b < ‖e (x i)‖ at hi
  obtain ⟨y,hy,hAy,h1,h0⟩ := h i
  apply hi.not_ge
  have he : x i = x ⬝ᵥ (A *ᵥ y) - ∑ j ∈ Finset.univ.erase i, x j * (A *ᵥ y) j := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right, h1, mul_one]
  rw [he, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun j _ => ?_
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy j)).trans (hx j)
  · rw [norm_neg, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun j hj => ?_
    rcases le_or_gt (‖e (x j)‖) b with h|h
    · rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hAy j)).trans h
    · rw [h0 j (Finset.mem_erase.mp hj).1.symm (hm j h)]
      simpa

private lemma triangular_section {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]
    (A : Matrix m k ℂ) (d : m → ℕ) (F : Amb) (hA : ∀ i j, A i j ∈ F)
    (h : ∀ i, ∃ y, (∀ j, ‖e (y j)‖ ≤ 1) ∧
      (∀ j, ‖e ((A *ᵥ y) j)‖ ≤ 1) ∧ (A *ᵥ y) i = 1 ∧
      ∀ j, i ≠ j → d j ≤ d i → (A *ᵥ y) j = 0) :
    ∃ B : Matrix k m ℂ, A * B = 1 ∧ (∀ i j, B i j ∈ F) ∧ (∀ i j, ‖e (B i j)‖ ≤ 1) := by
  obtain ⟨C,hC,hm,hv⟩ := bounded_factor_subfield (World.fin e).v F.toSubfield Aᵀ 1
    (fun i j => hA j i) (fun i j => by rw [one_apply]; split <;> simp)
    (fun x b hb hx => by rw [one_mulVec]; exact triangular e A d h x b hb hx)
  exact ⟨Cᵀ, by simpa using congrArg transpose hC.symm, fun i j => hm j i, fun i j => hv j i⟩

variable [JetMatAPI] [UnaryBasisAPI]
  {E : Geo} (good : E.Good p) {F : Amb} [NumberField F]
include good
local notation "w" => World.fin e

private lemma split {ι : Type} [Fintype ι] (P : ι → Pt)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho w (P i - P j) = 1)
    (n : ℕ) (d : ι → ℕ) (hd : ∀ i, d i ≤ n) (hs : ∑ i, d i < n) :
    ∃ B : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, ∀ i,
      jetRows E n F (P i) p (hd i) * B i = 1 ∧
      (∀ j, i ≠ j → jetRows E n F (P i) p (hd i) * B j = 0) ∧
      (∀ k l, B i k l ∈ F) ∧
      ∀ k l, ‖e (B i k l)‖ ≤ 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let A : Matrix (Σ i, Fin (d i)) (Fin n) ℂ :=
    of fun i => jetRows E n F (P i.1) p (hd i.1) i.2
  suffices ∃ B : Matrix (Fin n) (Σ i, Fin (d i)) ℂ,
      A * B = 1 ∧ (∀ i j, B i j ∈ F) ∧ ∀ i j, ‖e (B i j)‖ ≤ 1 by
    obtain ⟨B,hB,hm,hv⟩ := this
    refine ⟨fun i => B.submatrix id (fun l => ⟨i,l⟩), fun i =>
      ⟨?_, ?_, fun k l => hm k ⟨i,l⟩, fun k l => hv k ⟨i,l⟩⟩⟩
    · ext j k
      change (A * B) ⟨i,j⟩ ⟨i,k⟩ = _
      simp [hB, one_apply]
    · intro j hij
      ext k l
      change (A * B) ⟨i,k⟩ ⟨j,l⟩ = _
      simp [hB, one_apply, hij]
  refine triangular_section e A (fun i => i.2.val) F
    (fun i => jetRows_mem (hP i.1) n p (hd i.1) i.2) ?_
  rintro ⟨i,k⟩
  let s := ∑ j ∈ Finset.univ.erase i, Multiset.replicate (d j) (P j)
  have hc : k.val + s.card + 2 ≤ n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    simp only [s, Multiset.card_sum, Multiset.card_replicate]
    omega
  have far (Q) (hQ : Q ∈ s) : E.rho w (P i - Q) = 1 := by
    obtain ⟨j,hj,h⟩ := Multiset.mem_sum.mp hQ
    rw [(Multiset.mem_replicate.mp h).2]
    exact sep (Finset.mem_erase.mp hj).1.symm
  obtain ⟨y,hy,h0,h1,hz⟩ :=
    (delta_vec e good (hP i) (Fin.castLE (hd i) k) 1 s hc far).1
  rw [map_one, norm_one] at hy
  refine ⟨y, fun j => (le_sup e good y j).trans hy, fun j =>
    (row_le_sup e good (hP j.1) y (Fin.castLE (hd j.1) j.2)).trans hy, h1, ?_⟩
  rintro ⟨j,l⟩ ne hl
  by_cases hij : i = j
  · subst j
    have hl' : l.val < k.val := lt_of_le_of_ne hl (fun h => ne (by rw [Fin.ext h]))
    exact h0 (Fin.castLE (hd i) l) hl'
  · have hsub : Multiset.replicate (d j) (P j) ≤ s :=
      Finset.single_le_sum (f := fun j => Multiset.replicate (d j) (P j))
        (fun _ _ => Multiset.zero_le _) (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    have hcnt : d j ≤ s.count (P j) := by simpa using Multiset.count_le_of_le (P j) hsub
    exact hz _ (hP j) (Fin.castLE (hd j) l) (l.isLt.trans_le hcnt)

private lemma touch {G : Amb} [NumberField G]
    {P Q : Pt} (hP : P ∈ Defined E F) (hQ : Q ∈ Defined E G)
    (n : ℕ) (i j : Fin n) :
    ‖e ((jetMat E n F P p * (jetMat E n G Q p)⁻¹) i j)‖ ≤
      E.rho w (P - Q) ^ (j.val - i.val) := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  let x := (jetMat E n G Q p)⁻¹.col j
  rcases le_or_gt j i with h|h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact (row_le_sup e good hP x i).trans (sup_col e hQ j)
  rcases eq_or_ne P Q with rfl|hne
  · rw [jetMat_flag hP hQ n p p h, map_zero, norm_zero]
    exact pow_nonneg (E.rho_nonneg ..) _
  have hr : E.rho w (P - Q) ∈ Set.Ioc 0 1 :=
    ⟨E.rho_pos w (sub_ne_zero.mpr hne), E.rho_le_one ..⟩
  apply le_of_mul_le_mul_left _ (pow_pos hr.1 i.val)
  rw [← pow_add, Nat.add_sub_of_le h.le]
  refine (row_le_gauss e good hP x hr i (by omega)).trans ?_
  rw [gaussS_center (Q := Q) le_rfl]
  exact gauss_col e good hQ j hr

private lemma dominate
    {m : ℕ} {P : Pt} (hP : P ∈ Defined E F)
    (Q : Fin m → Pt) (hQ : ∀ i, Q i ∈ Defined E F)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (sep : ∀ i, E.rho w (P - Q i) = r)
    (sep' : Pairwise fun i j => E.rho w (Q i - Q j) = r)
    (n : ℕ) {z d : ℕ} (hz : z ≤ n) (hd : d ≤ n)
    {a b : ℂ} (ha : ‖e a‖ ≤ r^z) (hb : r^(m*d) ≤ ‖e b‖)
    (x : Fin n → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hbx : ∀ j, ‖e (b * x j)‖ ≤ c)
    (hQx : ∀ i j, ‖e ((jetRows E n F (Q i) p hd *ᵥ x) j)‖ ≤ c)
    (j : Fin z) : ‖e (((a • jetRows E n F P p hz) *ᵥ x) j)‖ ≤ c := by
  have : NeZero n := ⟨by have := j.isLt; omega⟩
  have hb' := sup_le e E (b • x) hc hbx
  rw [map_smul, Submodule.coe_smul_of_tower, supS_smul] at hb'
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    ((prefix_le_gauss e good hP x hr hz j).trans ?_)
  by_contra! bad
  apply bad.not_ge
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb (supS_nonneg ..)).trans hb')
  rw [show m*d = ∑ _ : Fin m, d by simp]
  refine Gauss.perturb_bound e good Q hr (fun i => (sep i).le)
    (fun _ _ h => (sep' h).ge) (fun _ => d) ?_
  intro i
  obtain ⟨y,hy,ho,-⟩ := trunc e good (hQ i) x d ⟨zero_lt_one,le_rfl⟩ hc
    (fun j hj => by rw [one_pow, one_mul]; exact hQx i ⟨_,hj⟩)
  rw [gaussS_one] at hy
  rw [map_sub] at ho
  exact ⟨sect E y,hy.trans_lt bad,ho⟩

private lemma interpolate
    {m : ℕ} {P : Pt} (hP : P ∈ Defined E F)
    (Q : Fin m → Pt) (hQ : ∀ i, Q i ∈ Defined E F)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (sep : ∀ i, E.rho w (P - Q i) = r)
    (sep' : Pairwise fun i j => E.rho w (Q i - Q j) = r)
    (n : ℕ) {z d : ℕ} (hz : z ≤ n) (hd : d ≤ n)
    {a b : ℂ} (ma : a ∈ F) (ha : ‖e a‖ ≤ r^z)
    (mb : b ∈ F) (hb : r^(m*d) ≤ ‖e b‖) :
    ∃ A : Fin m → Matrix (Fin z) (Fin d) ℂ,
      (∀ i j k, A i j k ∈ F) ∧ (∀ i j k, ‖e (A i j k)‖ ≤ 1) ∧
      ∀ j k, ‖e ((a • jetRows E n F P p hz -
        ∑ i, A i * jetRows E n F (Q i) p hd) j k)‖ ≤ ‖e b‖ := by
  let D : Matrix (Fin n ⊕ Fin m × Fin d) (Fin n) ℂ :=
    of (Sum.elim (fun j k => if j = k then b else 0)
      (fun i => jetRows E n F (Q i.1) p hd i.2))
  have hD : ∀ i j, D i j ∈ F := by
    rintro (j|i) k
    · change (if j = k then b else 0) ∈ F
      split
      · exact mb
      · exact zero_mem _
    · exact jetRows_mem (hQ i.1) n p hd i.2 k
  have hDx (x : Fin n → ℂ) (j : Fin n) : (D *ᵥ x) (.inl j) = b * x j := by
    simp [D, mulVec, dotProduct]
  obtain ⟨C,hC,hm,hv⟩ := bounded_factor_subfield (w).v F.toSubfield D
    (a • jetRows E n F P p hz) hD (fun j k => mul_mem ma (jetRows_mem hP n p hz j k))
    (fun x _ hc hx => dominate e good hP Q hQ ⟨hr,hr'.le⟩ sep sep' n hz hd ha hb x hc
      (fun j => by rw [← hDx]; exact hx _) (fun i j => hx (.inr (i,j))))
  let A (i : Fin m) := C.submatrix id (fun k => Sum.inr (i,k))
  refine ⟨A, fun i j k => hm j (.inr (i,k)), fun i j k => hv j (.inr (i,k)), fun j k => ?_⟩
  have he : (C * D) j k =
      C j (.inl k) * b + ∑ i, (A i * jetRows E n F (Q i) p hd) j k := by
    rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact congrArg₂ (· + ·) (by simp [D]) rfl
  rw [hC, Matrix.sub_apply, he, Matrix.sum_apply, add_sub_cancel_right, map_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hv _ _)

end JetGauss

public theorem JetLocalAPI.proof [JetMatAPI] [UnaryBasisAPI] : JetLocalAPI where
  split good e := JetGauss.split e good
  contact good e := JetGauss.touch e good
  interp good e := JetGauss.interpolate e good

end OAI.NumberTheory.BSD.AG
