module
public import OAI.NumberTheory.BSD.C11.B.Correct
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
noncomputable section

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

open QHerm Tally

namespace Patch

variable (P : Patch) (a : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]

@[expose] public def bare : Biform (ι × Bool) :=
  P.hess ι - contract a (blocks (.refl _) (fun _ => P.q))

/-- Bare error bounds provided by energy-index inequalities. The second
says one has boundedness above as `x` varies arbitrarily on a pair off `y`. -/
public structure Pin (P : Patch) (a ε : ℝ) : Prop extends P.Close a ε where
  nonneg : 0 ≤ ε
  upper {ι : Type} [Fintype ι] [DecidableEq ι] (x y : QCol (ι × Bool)) :
    P.bare a ι (rankOne x) (rankOne y) ≤ 2 * ε * ‖x‖^2 * ‖y‖^2
  outside {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x y : QCol (ι × Bool))
    (hy : ∀ b, y (i,b) () = 0) : ∃ M : ℝ, ∀ z : QCol (ι × Bool),
    (∀ j, j ≠ i → ∀ b, z (j,b) () = x (j,b) ()) →
    P.bare a ι (rankOne z) (rankOne y) ≤ M

end Patch

public lemma contract_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ℝ)
    (e : ι ≃ κ) (q X Y : QHerm κ) :
    contract a (q.submatrix e) (X.submatrix e) (Y.submatrix e) = contract a q X Y := by
  have tr (M : Matrix κ κ ℍ) : (M.submatrix e e).qtr = M.qtr := by
    simp only [Matrix.qtr_sum_diag, Matrix.submatrix_apply]
    exact e.sum_comp (fun i => (M i i).re)
  simp only [contract_apply, inner_eq_qtr, cong_m, submatrix_m,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, tr]

namespace Patch

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section
variable (P : Patch) (a : ℝ)

public lemma bare_symm (X Y : QHerm (ι × Bool)) :
    P.bare a ι X Y = P.bare a ι Y X := by
  simp only [bare, LinearMap.sub_apply]
  rw [P.hess_symm, contract_symm]

set_option backward.isDefEq.respectTransparency false in
public lemma bare_equiv (e : ι ≃ κ) (X Y : QHerm (κ × Bool)) :
    P.bare a ι (X.submatrix (e.prodCongr (.refl _)))
               (Y.submatrix (e.prodCongr (.refl _))) =
      P.bare a κ X Y := by
  simp only [bare, LinearMap.sub_apply, P.hess_equiv]
  rw [← contract_submatrix a (e.prodCongr (.refl _)) _ X Y]
  congr 4
  ext r s : 2
  simp [blocks_apply]

end

public lemma contract_e (a : ℝ) (q : QHerm ι) (i j : ι) :
    contract a q (rankOne (QCol.e i)) (rankOne (QCol.e j)) =
    q.diag i * q.diag j - a⁻¹ * ‖q i j‖^2 := by
  rw [contract_rankOne, eval_e, eval_e, Matrix.frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow]
  simp [Matrix.mul_apply, QCol.e, ite_mul, mul_ite, apply_ite star]

namespace Pin

def pin (i : ι) (s : Bit) : QCol (ι × Bool) :=
  QCol.ofFun fun j => if j = (i,s.1) then qb s.2 else 0

omit [Fintype ι] in
lemma pin_one (i : ι) (s : Bit) :
    rankOne (pin i s) = rankOne (QCol.e (i,s.1)) := by
  ext j k : 2
  simp only [rankOne_apply, pin, QCol.ofFun_apply, QCol.e]
  split_ifs <;> simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]

lemma pin_norm (i : ι) (s : Bit) : ‖pin i s‖ = 1 := by
  rw [Matrix.frobenius_norm_def]
  simp [pin, apply_ite Norm.norm, ite_pow]

set_option backward.isDefEq.respectTransparency false in
lemma pin_sum (x : QCol (ι × Bool)) :
    ∑ s, ∑ i, bit i s x • pin i s = x := by
  rw [Finset.sum_comm]
  ext ⟨j,b⟩ ⟨⟩ : 1
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, pin, QCol.ofFun_apply,
    Prod.mk.injEq, smul_ite, smul_zero]
  cases b <;> simp [bit, qb.sum_repr']

variable {P : Patch} {a ε : ℝ} (hp : P.Pin a ε)
include hp

lemma diff0 {i j : ι} (h : i ≠ j) (s t : Bit) :
    P.bare a ι (rankOne (pin i s)) (rankOne (pin j t)) = 0 := by
  simp [pin_one, bare, hp.diff h, contract_e, diag, blocks_apply, h]

lemma diag_pin (i j : ι) (s t : Bit) :
    |P.bare a ι (rankOne (pin i s)) (rankOne (pin j t))| ≤ ε := by
  by_cases h : i = j
  · subst j
    simpa [pin_one, bare, contract_e, diag, blocks_apply] using hp.same i s.1 t.1
  · simpa only [hp.diff0 h, abs_zero] using hp.nonneg

omit hp

section
variable {ν : Type}

def cross (x y : QCol ν) : QHerm ν where
  m := x * yᴴ + y * xᴴ
  herm := by simp [add_comm]

def polar : QCol ν →ₗ[ℝ] QCol ν →ₗ[ℝ] QHerm ν := by
  refine (2⁻¹ : ℝ) • LinearMap.mk₂ ℝ cross ?_ ?_ ?_ ?_ <;> intros <;>
  ext : 1 <;> simp [cross, Matrix.add_mul, Matrix.mul_add] <;> abel

lemma polar_comm (x y : QCol ν) : polar x y = polar y x := by
  ext : 1; simp [polar, cross, add_comm]

lemma polar_self (x : QCol ν) : polar x x = rankOne x := by
  ext : 1
  simp [polar, cross, ← two_smul ℝ, smul_smul]

lemma rankPlus (x y : QCol ν) :
    rankOne (x+y) = rankOne x + rankOne y + polar x y + polar x y := by
  simp [← polar_self, polar_comm y x]
  abel

lemma rankMinus (x y : QCol ν) :
    rankOne (x-y) = rankOne x + rankOne y - polar x y - polar x y := by
  simp [← polar_self, polar_comm y x]
  abel
end

def coeff (P : Patch) (a : ℝ) (s t u v : Bit) (i j k l : ι) : ℝ :=
  P.bare a ι (polar (pin i s) (pin j t)) (polar (pin k u) (pin l v))

include hp

lemma upper' {x y : QCol (ι × Bool)} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    P.bare a ι (rankOne x) (rankOne y) ≤ 32 * ε := by
  calc
    _ ≤ _ := hp.upper x y
    _ ≤ 2 * ε * 2^2 * 2^2 := by have := hp.nonneg; gcongr
    _ = _ := by ring

lemma coeff_bound (s t u v : Bit) (i j k l : ι) :
    |coeff P a s t u v i j k l| ≤ 100 * ε := by
  have a1 (i j : ι) (s t) : ‖pin i s + pin j t‖ ≤ 2 := by
    apply le_trans (norm_add_le _ _)
    norm_num [pin_norm]
  have a2 (i j : ι) (s t) : ‖pin i s - pin j t‖ ≤ 2 := by
    apply le_trans (norm_sub_le _ _)
    norm_num [pin_norm]
  have pp := hp.upper' (a1 i j s t) (a1 k l u v)
  have pm := hp.upper' (a1 i j s t) (a2 k l u v)
  have mp := hp.upper' (a2 i j s t) (a1 k l u v)
  have mm := hp.upper' (a2 i j s t) (a2 k l u v)
  simp [rankPlus, rankMinus] at pp pm mp mm
  unfold coeff
  cash [hp.nonneg, hp.diag_pin i k s u, hp.diag_pin j k t u,
    hp.diag_pin i l s v, hp.diag_pin j l t v]

lemma tube (i : ι) (s : Bit) (x y : QCol (ι × Bool))
    (hy : ∀ b, y (i,b) () = 0) :
    ∃ M : ℝ, ∀ t : ℝ,
      t^2 * P.bare a ι (rankOne (pin i s)) (rankOne y) +
        2*t * P.bare a ι (polar (pin i s) x) (rankOne y) ≤ M := by
  obtain ⟨M,h⟩ := hp.outside i x y hy
  refine ⟨M - P.bare a ι (rankOne x) (rankOne y), fun t => ?_⟩
  specialize h (t • pin i s + x) (fun j hj b => by simp [pin,hj])
  simp [rankPlus, rankOne_smul] at h
  cash

lemma tube_le (i : ι) (s : Bit) (y : QCol (ι × Bool))
    (hy : ∀ b, y (i,b) () = 0) :
    P.bare a ι (rankOne (pin i s)) (rankOne y) ≤ 0 := by
  obtain ⟨M,h⟩ := hp.tube i s 0 y hy
  simp only [map_zero, LinearMap.zero_apply, mul_zero, add_zero] at h
  generalize P.bare a ι (rankOne (pin i s)) (rankOne y) = u at *
  cash [h (√((M+1)/u))]

lemma tube_zero (i : ι) (s : Bit) (x y : QCol (ι × Bool))
    (hy : ∀ b, y (i,b) () = 0) (h0 : P.bare a ι (rankOne (pin i s)) (rankOne y) = 0) :
    P.bare a ι (polar (pin i s) x) (rankOne y) = 0 := by
  obtain ⟨M,h⟩ := hp.tube i s x y hy
  simp only [h0, mul_zero, zero_add] at h
  generalize P.bare a ι (polar (pin i s) x) (rankOne y) = u at *
  cash [h ((M+1)/(2*u))]

lemma coeff_zero (s t u v : Bit) (i j k l : ι) (ik : i ≠ k) (il : i ≠ l) :
    coeff P a s t u v i j k l = 0 := by
  have yp (b) : (pin k u + pin l v) (i,b) () = 0 := by simp [pin,ik,il]
  have ym (b) : (pin k u - pin l v) (i,b) () = 0 := by simp [pin,ik,il]
  have tp := hp.tube_zero i s (pin j t) _ yp
  have tm := hp.tube_zero i s (pin j t) _ ym
  have np := hp.tube_le i s _ yp
  have nm := hp.tube_le i s _ ym
  simp [rankPlus, rankMinus, hp.diff0 ik, hp.diff0 il] at tp tm np nm
  specialize tp (by cash)
  specialize tm (by cash)
  unfold coeff
  cash

lemma coeff_shape (s t u v : Bit) (i j k l : ι)
    (h : coeff P a s t u v i j k l ≠ 0) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have aux (s t u v : Bit) (i j k l : ι)
      (h : coeff P a s t u v i j k l ≠ 0) : i = k ∨ i = l := by
    by_contra! hh
    exact h (hp.coeff_zero s t u v i j k l hh.1 hh.2)
  have h₁ := aux _ _ _ _ _ _ _ _ h
  have h₂ := aux t s u v j i k l (by unfold coeff; rw [polar_comm]; exact h)
  have h₃ := aux u v s t k l i j (by unfold coeff; rw [bare_symm]; exact h)
  have h₄ := aux v u s t l k i j (by unfold coeff; rw [polar_comm, bare_symm]; exact h)
  clear h aux
  grind

omit hp

lemma coeff_perm (s t u v : Bit) (i j k l : ι) (e : Equiv.Perm ι) :
    coeff P a s t u v (e i) (e j) (e k) (e l) = coeff P a s t u v i j k l := by
  have aux (i j : ι) (s t : Bit) :
      (polar (pin (e i) s) (pin (e j) t)).submatrix (e.prodCongr (.refl _)) =
        polar (pin i s) (pin j t) := by
    ext ⟨r,b⟩ ⟨u,c⟩ : 2
    simp [polar, cross, Matrix.mul_apply, pin]
  unfold coeff
  rw [← bare_equiv P a e, aux, aux]

omit [Fintype ι] in
lemma perm2 (i j k l : ι) (ij : i ≠ j) (kl : k ≠ l) :
    ∃ e : Equiv.Perm ι, e i = k ∧ e j = l := by
  let s := Equiv.swap i k
  have hi : s i = k := by simp [s]
  refine ⟨s.trans (Equiv.swap (s j) l), ?_, by simp⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (s.injective.ne ij) (hi ▸ kl), hi]

include hp

lemma coeff_form (s t u v : Bit) :
    ∃ A B : ℝ, ∃ D : ι → ℝ, |A| ≤ 100 * ε ∧ |B| ≤ 100 * ε ∧ (∀ i, |D i| ≤ 300 * ε) ∧
      ∀ i j k l, coeff P a s t u v i j k l =
        (if i = k then if j = l then A else 0 else 0) +
        (if j = k then if i = l then B else 0 else 0) +
        (if i = j then if i = k then if i = l then D i else 0 else 0 else 0) := by
  let C := coeff P a s t u v (ι := ι)
  obtain ⟨A, B, hA, hB, eq⟩ : ∃ A B : ℝ, |A| ≤ 100 * ε ∧ |B| ≤ 100 * ε ∧
      ∀ i j : ι, i ≠ j → C i j i j = A ∧ C i j j i = B := by
    by_cases h : ∃ i j : ι, i ≠ j
    · obtain ⟨i,j,h⟩ := h
      refine ⟨C i j i j, C i j j i, hp.coeff_bound .., hp.coeff_bound .., fun k l h' => ?_⟩
      obtain ⟨e,rfl,rfl⟩ := perm2 _ _ _ _ h h'
      exact ⟨coeff_perm .., coeff_perm ..⟩
    · have : |(0:ℝ)| ≤ 100 * ε := by cash [hp.nonneg]
      exact ⟨0, 0, this, this, fun i j hij => (h ⟨i,j,hij⟩).elim⟩
  refine ⟨A, B, fun i => coeff P a s t u v i i i i - A - B, hA, hB,
    fun i => by cash [hp.coeff_bound s t u v i i i i], fun i j k l => ?_⟩
  specialize eq i j
  have := hp.coeff_shape s t u v i j k l
  dsimp [C] at eq
  grind

omit hp

def slice (P : Patch) (a : ℝ) (s t u v : Bit) (x y : QCol (ι × Bool)) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, bit i s x * bit j t x *
    (bit k u y * bit l v y * coeff P a s t u v i j k l)

lemma pin_expand (x : QCol (ι × Bool)) :
    rankOne x = ∑ s, ∑ t, ∑ i, ∑ j,
      (bit i s x * bit j t x) • polar (pin i s) (pin j t) := by
  rw [← polar_self]
  conv => lhs; arg 1; rw [← pin_sum x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h (p : QCol (ι × Bool)) : polar p x =
      ∑ t, ∑ j, bit j t x • polar p (pin j t) := by
    conv => lhs; rw [← pin_sum x]
    simp
  simp only [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  simp only [smul_smul]

lemma slice_sum (x y : QCol (ι × Bool)) :
    P.bare a ι (rankOne x) (rankOne y) =
      ∑ s, ∑ t, ∑ u, ∑ v, slice P a s t u v x y := by
  rw [pin_expand]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [pin_expand]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [sum4_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
set_option backward.isDefEq.respectTransparency false in
lemma bit_mul (x : QCol (ι × Bool)) (i : ι) (s t : Bit) :
    |bit i s x * bit i t x| ≤ ∑ b, ‖x (i,b) ()‖^2 := by
  have h (s : Bit) : bit i s x ^ 2 ≤ ∑ b, ‖x (i,b) ()‖^2 := by
    have g : |bit i s x| ≤ ‖x (i,s.1) ()‖ := by
      simpa [bit] using abs_real_inner_le_norm (qb s.2) (x (i,s.1) ())
    apply le_trans (sq_le_sq.mpr (g.trans (le_abs_self _)))
    exact Finset.single_le_sum (f := fun b => ‖x (i,b) ()‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  cash [h s, h t, sq_nonneg (bit i s x - bit i t x), sq_nonneg (bit i s x + bit i t x)]

def cost (x y : QCol (ι × Bool)) :=
  diagCost (rankOne x) (rankOne y) + ∑ s, ∑ t, moment s t x y ^ 2

omit [DecidableEq ι] in
lemma diag_le_cost (x y : QCol (ι × Bool)) :
    0 ≤ diagCost (rankOne x) (rankOne y) ∧
    diagCost (rankOne x) (rankOne y) ≤ cost x y := by
  unfold cost
  refine ⟨?_, le_add_of_nonneg_right
    (Finset.sum_nonneg $ fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  rw [diagCost_rankOne]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
lemma moment_le_cost (s t u v : Bit) (x y : QCol (ι × Bool)) :
    |moment s u x y * moment t v x y| ≤ cost x y := by
  have h (s u) : moment s u x y ^ 2 ≤ cost x y := by
    apply le_trans _ (le_add_of_nonneg_left (diag_le_cost x y).1)
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ t, moment s t x y ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    exact Finset.single_le_sum (f := fun t => moment s t x y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
  cash [h s u, h t v, sq_nonneg (moment s u x y - moment t v x y),
    sq_nonneg (moment s u x y + moment t v x y)]

include hp

lemma slice_bound (s t u v : Bit) (x y : QCol (ι × Bool)) :
    |slice P a s t u v x y| ≤ 500 * ε * cost x y := by
  obtain ⟨A,B,D,hA,hB,hD,h⟩ := hp.coeff_form s t u v (ι := ι)
  have eq : slice P a s t u v x y =
      moment s u x y * moment t v x y * A + moment s v x y * moment t u x y * B +
      ∑ i, bit i s x * bit i t x * (bit i u y * bit i v y * D i) := by
    simp only [slice, h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, moment_apply,
      Finset.sum_mul_sum]
    simp [Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  have he := hp.nonneg
  apply le_trans (abs_add_le _ _)
  rw [show 500 * ε * cost x y =
    cost x y * (100 * ε) + cost x y * (100 * ε) + cost x y * (300 * ε) by ring]
  apply add_le_add
  · apply le_trans (abs_add_le _ _)
    apply add_le_add <;> rw [abs_mul] <;>
      exact mul_le_mul (moment_le_cost ..) (by assumption) (abs_nonneg _)
        ((diag_le_cost x y).1.trans (diag_le_cost x y).2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (diag_le_cost x y).2 (by positivity))
  rw [diagCost_rankOne, Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul _ (D i), ← mul_assoc]
  have h1 := bit_mul x i s t
  have h2 := bit_mul y i u v
  cash [hD i]

public lemma estimate (x y : QCol (ι × Bool)) :
    |P.bare a ι (rankOne x) (rankOne y)| ≤
      (10^9 * ε) * (diagCost (rankOne x) (rankOne y) + ∑ s, ∑ t, moment s t x y ^ 2) := by
  rw [slice_sum]
  have aux {f : Bit → ℝ} {c : ℝ} (h : ∀ s, |f s| ≤ c) :
      |∑ s, f s| ≤ 8 * c := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum fun s _ => h s)
    simp [Bit]
  apply le_trans (aux fun s => aux fun t => aux fun u => aux fun v =>
    hp.slice_bound s t u v x y)
  change _ ≤ _ * cost x y
  cash [hp.nonneg, (diag_le_cost x y).1.trans (diag_le_cost x y).2]

end Pin
end Patch
end OAI.NumberTheory.BSD.C10
