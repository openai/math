module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Binary change of basis

`sym d A` acts on binary forms of degree d. Variables transform by
right multiplication of a row vector by the matrix A, monomials are
numbered by exponent of second variable. Thus first row of `sym d A`
is point evaluation at the first row of A; subsequent rows give higher
Taylor coefficients in the direction of the second row of A.

We need rather explicit formulas over rings. Work by coefficient
extraction in univariate polynomials.
-/

@[expose] public section
noncomputable section
namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Polynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

abbrev I (d : ℕ) := Fin (d+1)

def lin (A : M R) (i : Fin 2) : R[X] := C (A 0 i) + C (A 1 i) * X

def col (A : M R) {d : ℕ} (j : I d) : R[X] := lin A 0 ^ (d-j.val) * lin A 1 ^ j.val

def sym (d : ℕ) (A : M R) : Matrix (I d) (I d) R :=
  .of fun i j => (col A j).coeff i

def term (a : R) (n m : ℕ) : R := a ^ (n-m) * n.choose m

/-- Order-m divided derivatives at the point (a,b). -/
def der (d m : ℕ) (a b : R) : Matrix (I m) (I d) R :=
  .of fun i j => term a (d-j.val) (m-i.val) * term b j i

variable {d : ℕ}

lemma map_sym (f : R →+* S) (A : M R) :
    (sym d A).map f = sym d (A.map f) := by
  ext i j
  simp [sym, ← coeff_map, col, lin]

lemma map_der (f : R →+* S) (m) (a b) :
    (der d m a b).map f = der d m (f a) (f b) := by
  ext
  simp [der, term]

lemma term_zero (a : R) {n m : ℕ} (h : n < m) : term a n m = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

lemma coeff_lin_pow (A : M R) (i) (n k : ℕ) :
    ((lin A i) ^ n).coeff k = A 1 i ^ k * term (A 0 i) n k := by
  rw [lin, add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  simp only [mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul]
  rw [Finset.sum_eq_single k, coeff_X_pow_self, mul_one, term, mul_assoc]
  · intro _ _ h
    simp [coeff_X_pow, h.symm]
  · intro h
    rw [Finset.mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma coeff_col (A : M R) (m : ℕ) (j : I d) :
    (col A j).coeff m =
    ∑ i : I m, A 1 0 ^ (m-i.val) * A 1 1 ^ i.val * der d m (A 0 0) (A 0 1) i j := by
  rw [col, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_lin_pow, coeff_lin_pow, der, Matrix.of_apply]
  ring

lemma coeff_col_zero (A : M R) {m} (hm : d < m) (j : I d) :
    (col A j).coeff m = 0 := by
  rw [coeff_col]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [der, Matrix.of_apply]
  rcases lt_or_ge j.val i.val with h|h
  · rw [term_zero _ h, mul_zero, mul_zero]
  · rw [term_zero _ (show d-j.val < m-i.val by omega), zero_mul, mul_zero]

lemma col_expand (A : M R) (j : I d) :
    col A j = ∑ i : I d, C (sym d A i j) * X ^ i.val := by
  ext m
  conv_rhs => rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  rcases lt_or_ge d m with h|h
  · rw [coeff_col_zero A h]
    exact (Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega), mul_zero])).symm
  · rw [Finset.sum_eq_single (⟨m, by omega⟩ : I d), ite_eq_left rfl, mul_one]
    · rfl
    · intro i _ hi
      rw [ite_eq_right (fun e => hi (Fin.ext e.symm)), mul_zero]
    · simp

lemma der_smul (m : I d) (a b x : R) (i : I m) (j : I d) :
    der d m (x * a) (x * b) i j = x ^ (d-m.val) * der d m a b i j := by
  simp only [der, Matrix.of_apply]
  rcases lt_or_ge j.val i.val with h|h
  · simp only [term_zero _ h, mul_zero]
  rcases lt_or_ge (d-j.val) (m.val-i.val) with h'|h'
  · simp only [term_zero _ h', zero_mul, mul_zero]
  rw [show d-m.val = (d-j.val-(m.val-i.val)) + (j.val-i.val) by omega, pow_add]
  simp only [term, mul_pow]
  ring

lemma sym_eval (A : M R) (j : I d) (x y : R) :
    ∑ i : I d, x ^ (d-i.val) * y ^ i.val * sym d A i j =
    (x * A 0 0 + y * A 1 0) ^ (d-j.val) * (x * A 0 1 + y * A 1 1) ^ j.val := by
  let B : M R := Matrix.of fun k l => (if k = 0 then x else y) * A k l
  have e (m : I d) : sym d B m j = x ^ (d-m.val) * y ^ m.val * sym d A m j := by
    simp only [sym, Matrix.of_apply, coeff_col, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : y ^ m.val = y ^ (m.val-i.val) * y ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [B, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, der_smul m, h, mul_pow]
    ring
  have := congrArg (evalRingHom 1) (col_expand B j)
  simp only [col, lin, map_mul, map_pow, map_add, map_sum, e] at this
  simpa [B] using this.symm

lemma lin_mul (A B : M R) (i) :
    lin (A * B) i = lin A 0 * C (B 0 i) + lin A 1 * C (B 1 i) := by
  simp only [lin, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

lemma col_mul (A B : M R) (j : I d) :
    col (A * B) j = ∑ i : I d, col A i * C (sym d B i j) := by
  have h := sym_eval (B.map C) j (lin A 0) (lin A 1)
  rw [← map_sym] at h
  rw [col, lin_mul, lin_mul]
  exact h.symm

lemma sym_mul (A B : M R) : sym d (A * B) = sym d A * sym d B := by
  ext
  rw [sym, Matrix.of_apply, col_mul, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_C]
  rfl

lemma sym_one : sym d (1 : M R) = 1 := by
  ext i j
  simp [sym, col, lin, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

lemma pow_dvd_sym (A : M R) (i j : I d) :
    A 0 1 ^ (j.val - i.val) ∣ sym d A i j := by
  rw [sym, Matrix.of_apply, coeff_col]
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
  rw [der, Matrix.of_apply]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

lemma sym_zero_of_lt (A : M R) (h : A 0 1 = 0) {i j : I d} (e : i < j) :
    sym d A i j = 0 := by
  have t := pow_dvd_sym A i j
  rw [h, zero_pow (Nat.sub_pos_of_lt (show i.val < j.val from e)).ne'] at t
  exact zero_dvd_iff.mp t

lemma der_mul (a b : R) (A : M R) (m : I d) :
    sym m A * der d m (a * A 0 0 + b * A 1 0) (a * A 0 1 + b * A 1 1) =
    der d m a b * sym d A := by
  let B : M R[X] := !![C a, C b; 1, X]
  let V := der d m (a * A 0 0 + b * A 1 0) (a * A 0 1 + b * A 1 1)
  have l (j : I d) :
      sym d (B * A.map C) m j = ∑ k : I m, col A k * C (V k j) := by
    rw [sym, Matrix.of_apply, coeff_col]
    have e (i : Fin 2) : (B * A.map C) 0 i = C (a * A 0 i + b * A 1 i) := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have f (i : Fin 2) : (B * A.map C) 1 i = lin A i := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, lin, mul_comm X]
    rw [e, e, f, f, ← map_der]
    rfl
  ext i j
  have r (k : I d) : (sym d B m k).coeff i = der d m a b i k := by
    rw [sym, Matrix.of_apply, coeff_col]
    change (∑ l : I m, 1 ^ (m.val-l.val) * X ^ l.val * der d m (C a) (C b) l k).coeff i = _
    rw [← map_der, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, one_pow, one_mul, Matrix.map_apply, coeff_mul_C, coeff_X_pow,
      ← Fin.ext_iff]
    simp
  have h := (l j).symm
  rw [sym_mul, ← map_sym, Matrix.mul_apply] at h
  have t := congrArg (lcoeff R i.val) h
  simp only [Matrix.map_apply, map_sum, lcoeff_apply, coeff_mul_C, r] at t
  exact t

def widen {m : I d} (i : I m) : I d := ⟨i, by omega⟩

lemma der_axis (m : I d) (i : I m) (j : I d) :
    der d m (1 : R) 0 i j =
      if widen i = j then (Nat.choose (d-i.val) (m.val-i.val) : R) else 0 := by
  rw [der, Matrix.of_apply]
  rcases lt_trichotomy j.val i.val with h|h|h
  · rw [term_zero _ h, mul_zero, ite_eq_right (fun e => h.ne' (congrArg Fin.val e))]
  · replace h : widen i = j := Fin.ext h.symm
    subst j
    simp [term, widen]
  · rw [ite_eq_right (fun e => h.ne (congrArg Fin.val e)), term, term, zero_pow (by omega), zero_mul, mul_zero]

lemma sym_mul_der (A : M R) (m : I d) (i : I m) (j : I d) :
    (sym m A * der d m (A 0 0) (A 0 1)) i j =
    Nat.choose (d-i.val) (m.val-i.val) * sym d A (widen i) j := by
  have h := der_mul 1 0 A m
  simp only [one_mul, zero_mul, add_zero] at h
  rw [h, Matrix.mul_apply]
  simp [der_axis]

end OAI.LinearAlgebra.Langlands.BinaryJet

/-!
# Monomial slices

A consecutive block of columns is given by the lower-degree matrix,
multiplied on left by a Toeplitz factor (i.e. multiplication by a
polynomial in output coordinates).
-/

namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Polynomial

variable {R : Type*} [CommSemiring R]
  {d e l : ℕ} (A : M R)

def toe (p : R[X]) (d e : ℕ) : Matrix (I d) (I e) R :=
  .of (fun i j => (p * X ^ j.val).coeff i)

lemma toe_apply (p : R[X]) (i : I d) (j : I e) :
    toe p d e i j = if j.val ≤ i.val then p.coeff (i.val - j.val) else 0 := by
  rw [toe, Matrix.of_apply, coeff_mul_X_pow']

def shift (h : l + e ≤ d) (j : I e) : I d := ⟨l+j.val, by omega⟩

def slicePoly (d e l : ℕ) : R[X] := lin A 1 ^ l * lin A 0 ^ (d-(l+e))

lemma coeff_zero_slicePoly : (slicePoly A d e l).coeff 0 = A 0 1 ^ l * A 0 0 ^ (d-(l+e)) := by
  simp [slicePoly, coeff_lin_pow, term]

lemma sym_shift (h : l + e ≤ d) (i : I d) (j : I e) :
    sym d A i (shift h j) =
    (toe (slicePoly A d e l) d e * sym e A) i j := by
  have eq : col A (shift h j) = slicePoly A d e l * col A j := by
    rw [col, col, slicePoly,
      show d - (shift h j).val = (d-(l+e)) + (e-j.val) by dsimp [shift]; omega]
    simp only [shift, pow_add]
    ring
  rw [sym, Matrix.of_apply, eq, col_expand, Finset.mul_sum, ← lcoeff_apply, map_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lcoeff_apply, mul_comm (C _), ← mul_assoc, coeff_mul_C]
  rfl

/-- A triangular matrix doesn't lower order of vanishing. -/
lemma toe_vanish (p : R[X]) (x : I e → R) (m : ℕ) (hx : ∀ j : I e, j.val < m → x j = 0)
    (i : I d) (hi : i.val < m) : (toe p d e).mulVec x i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [toe_apply]
  split_ifs with h
  · rw [hx j (h.trans_lt hi), mul_zero]
  · rw [zero_mul]

lemma vanish_of_toe [NoZeroDivisors R] (le : e ≤ d) (p : R[X]) (hp : p.coeff 0 ≠ 0)
    (x : I e → R) (m : ℕ)
    (h : ∀ i : I d, i.val < m → (toe p d e).mulVec x i = 0)
    (j : I e) (hj : j.val < m) : x j = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    specialize h ⟨j.val, by omega⟩ hj
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
    · simpa [toe_apply, hp] using h
    intro k _ hkj
    rw [toe_apply]
    dsimp
    split_ifs with h
    · rw [ih k (lt_of_le_of_ne h hkj) (h.trans_lt hj), mul_zero]
    · rw [zero_mul]

end OAI.LinearAlgebra.Langlands.BinaryJet


end
end

/-!
# Hermite interpolation at projective points
-/

namespace OAI.LinearAlgebra.Langlands.BinaryJet
variable {R : Type*} [CommSemiring R] {d : ℕ}

private lemma drop (A : M R) (x : I (d+1) → R) (hx : x 0 = 0) :
    (sym (d+1) A).mulVec x =
    (toe (slicePoly A (d+1) d 1) (d+1) d).mulVec
      ((sym d A).mulVec (fun j => x j.succ)) := by
  rw [Matrix.mulVec_mulVec]
  ext i
  conv_lhs => rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx, mul_zero, zero_add]
  have h : 1 + d ≤ d + 1 := by omega
  have e (j : I d) : j.succ = shift h j := Fin.ext (Nat.add_comm _ _)
  simp_rw [e, sym_shift]
  rfl

private lemma zero (A B : M R) (h : B * A = 1)
    (x : I d → R) (hx : (sym d A).mulVec x = 0) : x = 0 := by
  have := congrArg ((sym d B).mulVec) hx
  rwa [Matrix.mulVec_mulVec, ← sym_mul, h, sym_one, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {ι : Type*} [Fintype ι]

private lemma positive (n : ι → ℕ) (hn : d < ∑ i, n i) : ∃ i, 0 < n i := by
  by_contra! h
  exact (not_lt_of_ge (by simp [show ∀ i, n i = 0 by simpa using h])) hn

/-- A form of degree d vanishing to order nᵢ at distinct projective
points with d < ∑ nᵢ is zero. The distinctness condition says the
first row in the relative basis change has nonzero second entry. -/
public lemma hermite [NoZeroDivisors R]
    (A B : ι → M R) (ab : ∀ i, A i * B i = 1) (ba : ∀ i, B i * A i = 1)
    (sep : Pairwise (fun i j => (A i * B j) 0 1 ≠ 0))
    (n : ι → ℕ) (hn : d < ∑ i, n i) (x : I d → R)
    (hx : ∀ i (j : I d), j.val < n i → (sym d (A i)).mulVec x j = 0) :
    x = 0 := by
  classical
  induction d generalizing A B n with
  | zero =>
    obtain ⟨i, h⟩ := positive n hn
    exact zero _ _ (ba i) _ (funext fun j => hx i j (by omega))
  | succ d ih =>
    obtain ⟨k, hk⟩ := positive n hn
    apply zero _ _ (ba k)
    let y := (sym (d+1) (A k)).mulVec x
    have hy : y 0 = 0 := hx k 0 hk
    suffices (fun j : I d => y j.succ) = 0 from
      funext (Fin.cases hy (fun j => congrFun this j))
    let n' i := if i = k then n i - 1 else n i
    refine ih (fun i => A i * B k) (fun i => A k * B i)
      (fun i => by rw [← mul_assoc, mul_assoc _ (B k), ba, mul_one, ab])
      (fun i => by rw [← mul_assoc, mul_assoc _ (B i), ba, mul_one, ab])
      ?_ n' ?_ _ ?_
    · intro i j h
      rw [← mul_assoc, mul_assoc _ (B k), ba, mul_one]
      exact sep h
    · have e (i) : n i = n' i + if i = k then 1 else 0 := by
        unfold n'; split <;> grind
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib] at hn
      simpa using hn
    intro i j hj
    by_cases hi : i = k
    · subst i
      simp only [n', ite_true] at hj
      rw [ab, sym_one, Matrix.one_mulVec]
      exact hx k j.succ (show j.val + 1 < n k by omega)
    have hp : (slicePoly (A i * B k) (d+1) d 1).coeff 0 ≠ 0 := by
      rw [coeff_zero_slicePoly, show d+1-(1+d)=0 by omega, pow_one, pow_zero, mul_one]
      exact sep hi
    simp only [n', ite_eq_right hi] at hj
    refine vanish_of_toe (Nat.le_succ d) _ hp _ _ ?_ j hj
    rw [← drop _ y hy]
    unfold y
    rw [Matrix.mulVec_mulVec, ← sym_mul, mul_assoc, ba, mul_one]
    exact hx i

end OAI.LinearAlgebra.Langlands.BinaryJet
