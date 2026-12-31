module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Apple
import Mathlib.NumberTheory.Chebyshev

/-!
# Finite rows on one axis

Slots have positive lengths; writes `I m` for length `m+1`. For each site
we have a pair of mutually inverse basis matrices. Prefix rows are
defined even when the lengths mismatch (we work with eventual length
constraints).

Also use homogeneous divided derivatives, whose comparison factor
need not be a unit; we only need that its absolute value is not too
small at a given prime. This follows via lcm denominators for the
inverse matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet
open Matrix (transpose)
open scoped Matrix

variable (R : Type) [CommRing R]

/-- Injection at an offset. -/
def pad (m d : ℕ) (l : ℕ) : Matrix (I m) (I d) R :=
  .of fun i j => if l+i.val = j.val then 1 else 0

lemma pad_self (m) : pad R m m 0 = 1 := by
  ext; simp [pad, Matrix.one_apply, Fin.ext_iff]

variable {α : Type} {m d l : ℕ}

variable {R}

lemma pad_mul (h : l + m ≤ d) (B : Matrix (I d) α R) (i j) :
    (pad R m d l * B) i j = B (shift h i) j := by
  simp only [Matrix.mul_apply, pad, Matrix.of_apply,
    show l + i.val = (shift h i).val from rfl, ← Fin.ext_iff]
  simp

lemma pad_transpose (h : l + m ≤ d) :
    pad R m d l * (pad R m d l)ᵀ = 1 := by
  ext i j : 1
  rw [pad_mul h]
  simp [pad, shift, Matrix.one_apply, ← Fin.ext_iff, eq_comm]

lemma pad_pad (h : l + m ≤ d) (n k) :
    pad R m d l * pad R d n k = pad R m n (k+l) := by
  ext; rw [pad_mul h]; simp [pad, shift, add_assoc]

variable (F : LField)

/-- Unimodular Taylor matrix. -/
def mat (P : Apple) (d : ℕ) := sym d (P.basis F)

def back (P : Apple) (d : ℕ) := sym d (P.dual F)

def row (P : Apple) (m d : ℕ) := pad (𝓞 F) m d 0 * mat F P d

/-- Derivative matrix. -/
def grad (P : Apple) (m d : ℕ) :=
  der d m (P.basis F 0 0) (P.basis F 0 1)

lemma basis_origin : Apple.origin.basis F = 1 := by
  rw [Apple.origin, Apple.basis_site]
  ext i j : 1; fin_cases i <;> fin_cases j <;>
    simp [Site.basis, Site.twist, Site.zeta, Site.phase, Site.plain, Site.aux, Site.nDen,
      Site.nNum, Site.transverse]

lemma basis_infinity : Apple.infinity.basis F = !![0,1; -1,0] := by
  rw [Apple.infinity, Apple.basis_site]
  ext i j : 1; fin_cases i <;> fin_cases j <;>
    simp [Site.basis, Site.twist, Site.zeta, Site.phase, Site.plain, Site.aux, Site.nDen,
      Site.nNum, Site.transverse]

lemma mat_origin (d) : mat F .origin d = 1 := by
  rw [mat, basis_origin, sym_one]

lemma row_origin (m d) : row F .origin m d = pad (𝓞 F) m d 0 := by
  rw [row, mat_origin, Matrix.mul_one]

variable {F} {P : Apple}

lemma mat_back (hP : P.Over F) (d) :
    mat F P d * back F P d = 1 := by rw [mat, back, ← sym_mul, hP.inv, sym_one]

lemma back_mat (hP : P.Over F) (d) : back F P d * mat F P d = 1 :=
  mul_eq_one_comm.mp (mat_back hP d)

lemma row_back (hP : P.Over F) (m d) :
    row F P m d * back F P d = pad (𝓞 F) m d 0 := by
  rw [row, Matrix.mul_assoc, mat_back hP, Matrix.mul_one]

lemma row_inv (hP : P.Over F) (h : m ≤ d) :
    ∃ B : Matrix (I d) (I m) (𝓞 F), row F P m d * B = 1 := by
  exact ⟨back F P d * (pad (𝓞 F) m d 0)ᵀ, by
    rw [← Matrix.mul_assoc, row_back hP, pad_transpose (by simpa)]⟩

/-- Prefix factorization of the gradient. -/
lemma grad_eq (hP : P.Over F) (h : m ≤ d) :
    grad F P m d = back F P m *
      Matrix.diagonal (fun i : I m => ((d-i.val).choose (m-i.val) : 𝓞 F)) *
      row F P m d := by
  have h₀ : 0+m ≤ d := by simpa
  rw [Matrix.mul_assoc, ← Matrix.one_mul (grad F P m d), ← back_mat hP m, Matrix.mul_assoc]
  congr 1
  ext i j : 1
  rw [Matrix.diagonal_mul, row, pad_mul h₀]
  simpa only [widen, shift, zero_add, grad, mat] using
    sym_mul_der (P.basis F) ⟨m, by omega⟩ i j

lemma grad_support (hP : P.Over F) (h : m ≤ d)
    {i : I m} {j : I d} (hn : (grad F P m d * back F P d) i j ≠ 0) : j.val ≤ m := by
  rw [grad_eq hP h, Matrix.mul_assoc, row_back hP] at hn
  by_contra! h
  refine hn ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [pad, Matrix.of_apply, ite_eq_right (by omega), mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
end
end

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet Chebyshev Nat

variable {F : LField} {P : Apple} {m d : ℕ}

private lemma abv_nat (v : FinPlace F) {n : ℕ} (h : n ≠ 0) :
    v.toPlace.abv n = ((v.p.val : ℝ) ^ n.factorization v.p.val)⁻¹ := by
  let p := v.p.val
  let k := ordCompl[p] n
  have h₁ : (k : 𝓞 F) ∉ v.asIdeal :=
    mt (v.natCast_mem _).mp (Nat.not_dvd_ordCompl v.p.property h)
  have h₂ : v.toPlace.abv k = 1 := by
    simpa using le_antisymm (v.abv_int_le_one (k : 𝓞 F))
      (le_of_not_gt (mt (v.abv_int_lt_one_iff _).mp h₁))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n v.p.val]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, v.abv_p, h₂, mul_one, inv_pow]

private lemma cheap (v : FinPlace F) (d : ℕ) :
    1 / (d+1:ℝ) ≤ v.toPlace.abv (lcmUpto (d+1)) := by
  rw [abv_nat v (lcmUpto_ne_zero _), factorization_lcmUpto _ v.p.property, ← one_div]
  apply one_div_le_one_div_of_le
  · have := v.p.property.pos
    positivity
  · exact_mod_cast Nat.pow_log_le_self v.p.val (show d+1 ≠ 0 by omega)

private lemma den (h : m ≤ d) (i : I m) :
    (d-i.val).choose (m-i.val) ∣ lcmUpto (d+1) := by
  apply (choose_dvd_lcmUpto (by omega)).trans
  exact Finset.lcm_mono (Finset.Icc_subset_Icc le_rfl (by omega))

public lemma grad_inv (v : FinPlace F) (hP : P.Over F) (h : m ≤ d) :
    ∃ (z : 𝓞 F) (B : Matrix (I d) (I m) (𝓞 F)), grad F P m d * B = z • 1 ∧
      1 / (d+1:ℝ) ≤ v.toPlace.abv z := by
  choose q hq using den h
  obtain ⟨A, hA⟩ := row_inv hP h
  let z : 𝓞 F := lcmUpto (d+1)
  refine ⟨z, A * Matrix.diagonal (fun i => (q i : 𝓞 F)) * mat F P m, ?_, ?_⟩
  · have diag : Matrix.diagonal (fun i => ((d-i.val).choose (m-i.val) : 𝓞 F) * q i)
        = z • 1 := by
      ext i j : 1
      by_cases e : i = j
      · subst j; simp [z, hq i]
      · simp [e]
    rw [grad_eq hP h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (row F P m d),
      hA, Matrix.mul_one, Matrix.mul_assoc (back F P m), Matrix.diagonal_mul_diagonal, diag,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, back_mat hP]
  · simpa [z] using cheap v d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis

/-!
### Hermite stacks

When depths sum to full length, we can stack prefix rows into a square
matrix that is invertible up to a local unit. Stacking uses an arbitrary
bijection; the property we need is row support in the union.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet

variable {F : LField} (v : FinPlace F) {d : ℕ}

private noncomputable abbrev red := Ideal.Quotient.mk v.asIdeal

private lemma red_ne (z) : red v z ≠ 0 ↔ v.toPlace.abv z = 1 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_int_lt_one_iff, not_lt]
  exact ⟨fun h => le_antisymm (v.abv_int_le_one _) h, fun e => e.ge⟩

private lemma reduced {A : Matrix (I d) (I d) (𝓞 F)}
    (h : ∀ x, (A.map (red v)).mulVec x = 0 → x = 0) :
    ∃ (z : 𝓞 F) (B : Matrix (I d) (I d) (𝓞 F)),
      A * B = z • 1 ∧ v.toPlace.abv z = 1 := by
  refine ⟨A.det, A.adjugate, A.mul_adjugate, (red_ne v _).mp ?_⟩
  rw [RingHom.map_det]
  intro e
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  exact hx (h x hx')

private lemma sep {P Q : Apple} (h : Q.Over F) (s : Apple.dist v P Q = 1) :
    ((P.basis F).map (red v) * (Q.dual F).map (red v)) 0 1 ≠ 0 := by
  have u := h.unit_zinv
  rw [← Matrix.map_mul, Matrix.map_apply, Apple.transition P h, map_mul]
  exact mul_ne_zero ((red_ne v _).mpr s) (u.map _).ne_zero

private lemma stackAux {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) {α : Type} [Fintype α] {P Q : α → M R}
    (inv : ∀ i, (P i).map f * (Q i).map f = 1)
    (s : Pairwise (fun i j => ((P i).map f * (Q j).map f) 0 1 ≠ 0))
    {n : α → ℕ} (hn : ∑ i, n i = d+1) :
    ∃ A : Matrix (I d) (I d) R,
      (∀ x, ∃ i, ∃ j : I d, j.val < n i ∧ A x = sym d (P i) j) ∧
      ∀ x, (A.map f).mulVec x = 0 → x = 0 := by
  classical
  let e : I d ≃ Σ i, Fin (n i) := Fintype.equivOfCardEq (by simp [hn, I])
  let slot (i) (j : Fin (n i)) : I d := ⟨j.val, j.isLt.trans_le (by
    rw [← hn]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  let A := Matrix.of fun x => sym d (P (e x).1) (slot _ (e x).2)
  refine ⟨A, (fun x => ⟨_, _, (e x).2.isLt, rfl⟩), ?_⟩
  intro x hx
  refine hermite _ _ inv (fun i => mul_eq_one_comm.mp (inv i))
    s n (by rw [hn]; omega) x ?_
  intro i j hj
  rw [← map_sym]
  have u := congrFun hx (e.symm ⟨i, ⟨j, hj⟩⟩)
  simp only [Matrix.mulVec, dotProduct, A, Matrix.map_apply, Matrix.of_apply] at u
  rw [Equiv.apply_symm_apply] at u
  exact u

public lemma stack {α : Type} [Fintype α] {P : α → Apple} (h : ∀ i, (P i).Over F)
    (s : Pairwise (fun i j => Apple.dist v (P i) (P j) = 1))
    {n : α → ℕ} (hn : ∑ i, n i = d+1) :
    ∃ A : Matrix (I d) (I d) (𝓞 F),
      (∀ x, ∃ i, ∃ j : I d, j.val < n i ∧ A x = mat F (P i) d j) ∧
      ∃ (z : 𝓞 F) (B : Matrix (I d) (I d) (𝓞 F)),
        A * B = z • 1 ∧ v.toPlace.abv z = 1 := by
  have inv i : ((P i).basis F).map (red v) * ((P i).dual F).map (red v) = 1 := by
    rw [← Matrix.map_mul, (h i).inv, Matrix.map_one] <;> simp
  obtain ⟨A, h₁, h₂⟩ := stackAux _ inv (fun i j hij => sep v (h j) (s hij)) hn
  exact ⟨A, h₁, reduced v h₂⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis

/-!
### Projection support and endpoints
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet
open scoped Matrix

variable {R : Type} [CommRing R] {m d l : ℕ}

public lemma mul_pad {α : Type} (h : l + m ≤ d) (B : Matrix α (I d) R) (i j) :
    (B * (pad R m d l)ᵀ) i j = B i (shift h j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pad, Matrix.of_apply,
    show l+j.val = (shift h j).val from rfl, ← Fin.ext_iff]
  simp

variable {F : LField} {P Q : Apple}

public lemma slice_support (hP : P.Over F) (h : l + m ≤ d) {i : I d} {j : I m}
    (hn : (mat F P d * (pad (𝓞 F) m d l)ᵀ * back F P m) i j ≠ 0) : j.val ≤ i.val := by
  have e : mat F P d * (pad (𝓞 F) m d l)ᵀ =
      toe (slicePoly (P.basis F) d m l) d m * mat F P m := by
    ext x y : 1
    rw [mul_pad h, mat, sym_shift]
    rfl
  rw [e, Matrix.mul_assoc, mat_back hP, Matrix.mul_one, toe_apply] at hn
  exact Classical.byContradiction (fun t => hn (ite_eq_right t))

open Polynomial in
public lemma infinity_support {i j : I d}
    (hn : mat F .infinity d i j ≠ 0) : i.val + j.val = d := by
  have h := basis_infinity F
  by_contra he
  apply hn
  simp [mat, h, sym, col, lin]
  rw [show -(X : (𝓞 F)[X]) = C (-1) * X by simp, mul_pow, ← map_pow, coeff_C_mul,
    coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Contact estimate for the change of basis. -/
public lemma dist_pow (v : FinPlace F) (h : Q.Over F) (i j : I d) :
    v.toPlace.abv ((mat F P d * back F Q d) i j) ≤
      Apple.dist v P Q ^ (j.val - i.val) := by
  have e : (P.det' F Q) ^ (j.val - i.val) ∣ (mat F P d * back F Q d) i j := by
    rw [mat, back, ← sym_mul]
    apply dvd_trans _ (pow_dvd_sym _ i j)
    rw [Apple.transition P h, mul_pow]
    exact dvd_mul_right ..
  obtain ⟨x, hx⟩ := e
  conv_lhs => rw [hx]
  simp only [map_mul, map_pow]
  exact mul_le_of_le_one_right (pow_nonneg (Apple.dist_nonneg ..) _) (v.abv_int_le_one _)

/-!
### Archimedean bounds

Using an auxiliary parameter t (take 0, or log inverse relative aperture).
-/

variable (f : 𝓞 F →+* ℂ)
open Real

private lemma sym_bound (A : M (𝓞 F)) {H : ℝ} (h : ∀ i j, ‖f (A i j)‖ ≤ exp H)
    (i j : I d) (t) :
    ‖f (sym d A i j)‖ ≤ exp (d * (H + exp (-t)) + i.val * t) := by
  change ‖(sym d A).map f i j‖ ≤ _
  rw [map_sym]
  apply (norm_sym_le _ h ..).trans
  rw [mul_add, add_assoc, exp_add, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (choose_le i t) (by positivity)

public lemma mat_bound (h : P.Over F) (i j : I d) (t) :
    ‖f (mat F P d i j)‖ ≤ exp (d * (P.height + exp (-t)) + i.val * t) :=
  sym_bound f _ (h.norm_basis f) i j t

public lemma back_bound (h : P.Over F) (i j : I d) :
    ‖f (back F P d i j)‖ ≤ exp (d * (P.height + 1)) := by
  simpa [back] using sym_bound f _ (h.norm_dual f) i j 0

public lemma grad_bound (h : P.Over F) (hm : m ≤ d) (i : I m) (j : I d) (t) :
    ‖f (grad F P m d i j)‖ ≤
      exp ((d-m : ℝ) * P.height + (d * exp (-t) + m * t)) := by
  change ‖(grad F P m d).map f i j‖ ≤ _
  rw [grad, map_der]
  apply (norm_der_le (h.norm_basis f ..) (h.norm_basis f ..) ⟨m, by omega⟩ i j).trans
  rw [exp_add, ← Nat.cast_sub hm, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (choose_le ⟨m, by omega⟩ t) (by positivity)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
