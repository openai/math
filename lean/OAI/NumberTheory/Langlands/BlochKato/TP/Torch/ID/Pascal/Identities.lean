module

public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Pascal blocks

A block maps to Taylor coefficients
at varying centre. Use powers of the denominator as input basis.
At the diagonal this is a product of signed Pascal-type matrices,
unimodular with controlled inverse. We normalize it to the identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal

open Matrix Finset

variable {F : Type*} [Field F] {k m L : ℕ}

def shift (L k m : ℕ) (x : F) : Matrix (Fin k) (Fin m) F :=
  .of fun t r => (L+r.val).choose (L+t.val) * x ^ (r.val - t.val)

private lemma stretch {a b : ℕ} (h : a ≤ b) (f : ℕ → F)
    (out : ∀ i, a ≤ i → f i = 0) :
    ∑ i ∈ range b, f i = ∑ i ∈ range a, f i :=
  (sum_subset (range_mono h) (fun i _ ni => out i (not_lt.mp <| mt mem_range.mpr ni))).symm

private lemma skip {a b : ℕ} (h : a ≤ b) (f : ℕ → F)
    (out : ∀ i, i < a → f i = 0) :
    ∑ i ∈ range b, f i = ∑ i ∈ range (b-a), f (a+i) :=
  calc _ = ∑ i ∈ range (a+(b-a)), f i := by rw [Nat.add_sub_of_le h]
       _ = _ := by rw [sum_range_add,sum_eq_zero (fun i hi => out i (mem_range.mp hi)),zero_add]

lemma shift_zero : shift L k k (0 : F) = 1 := by
  ext t r
  rw [shift,of_apply,one_apply]
  rcases lt_trichotomy r t with h|h|h
  · rw [ite_eq_right h.ne', Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · subst r; simp
  · rw [ite_eq_right h.ne, zero_pow (by omega), mul_zero]

lemma shift_mul (x y : F) : shift L k m x * shift L m m y = shift L k m (x+y) := by
  ext t r
  simp only [shift,Matrix.mul_apply,of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
     ((L+i).choose (L+t.val) : F)*x^(i-t.val)*((L+r.val).choose (L+i)*y^(r.val-i))),
     stretch (a := r.val+1) (by omega)]
  swap
  · intro i h
    rw [Nat.choose_eq_zero_of_lt (show L + r.val < L + i by omega),Nat.cast_zero,zero_mul,mul_zero]
  rcases lt_or_ge r.val t.val with h|h
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul]
  rw [skip (a := t.val) (by omega)]
  swap
  · intro i hi; rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul]
  rw [show r.val+1-t.val = (r.val-t.val)+1 by omega, add_pow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show t.val + i - t.val = i by omega, Nat.sub_sub]
  have c := congrArg (fun n : ℕ => (n : F)) (Nat.choose_mul (n := L+r.val)
    (show L + t.val ≤ L + (t.val+i) by omega))
  push_cast at c
  rw [show L+r.val - (L+t.val) = r.val - t.val by omega,
    show L+(t.val+i)-(L+t.val) = i by omega] at c
  linear_combination x^i*y^(r.val-(t.val+i)) * c

def sheet (L k m : ℕ) (x : F) : Matrix (Fin k) (Fin m) F :=
  .of fun t r => (L+r.val+t.val).choose t.val / (1+x)^(L+r.val+t.val+1)

lemma sheet_zero :
    sheet L k k (0 : F) = (shift L k k 1)ᵀ * shift 0 k k 1 := by
  ext t r
  simp only [sheet,of_apply,add_zero,one_pow,div_one,Matrix.mul_apply,transpose_apply,shift,
    mul_one,zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ((L+t.val).choose (L+i) : F) * r.val.choose i),stretch (a := t.val+1) (by omega)]
  swap
  · intro i h; rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  rw [show L+r.val+t.val = r.val + (L+t.val) by omega,Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => r.val.choose i * (L+t.val).choose j)]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [Nat.cast_mul,mul_comm]
  congr 2
  rw [show t.val-i = L+t.val-(L+i) by omega,Nat.choose_symm (by omega)]

def left (L k : ℕ) : Matrix (Fin k) (Fin k) F :=
  shift 0 k k (-1) * (shift L k k (-1))ᵀ

def block (L k : ℕ) (x : F) : Matrix (Fin k) (Fin k) F :=
  left L k * sheet L k k x

lemma block_zero : block L k (0 : F) = 1 := by
  rw [block,sheet_zero,left,Matrix.mul_assoc,
    ← Matrix.mul_assoc (_)ᵀ,←transpose_mul,shift_mul,add_neg_cancel,
    shift_zero,transpose_one,Matrix.one_mul,shift_mul,neg_add_cancel,shift_zero]

def low (L k m : ℕ) (x : F) : Matrix (Fin m) (Fin k) F :=
  shift 0 m m (-x) * sheet L m k (0 : F)

def high (L k m : ℕ) (y : F) : Matrix (Fin k) (Fin m) F :=
  left L k * shift 0 k m (-y)

def err (L k m : ℕ) (x : F) : Matrix (Fin k) (Fin k) F :=
  sheet L k k x - shift 0 k m (-x) * sheet L m k (0 : F)

lemma difference (x y : F) :
    block L k (x+y) - high L k m y * low L k m x = left L k * err L k m (x+y) := by
  rw [high,low,Matrix.mul_assoc,← Matrix.mul_assoc (shift 0 k m (-y)),shift_mul,← neg_add_rev,
    block,err,mul_sub]

private lemma coeff (n i t : ℕ) :
    (t+i).choose t * (n+(t+i)).choose (t+i) =
    (n+t).choose t * (n+t+i).choose i := by
  have h := Nat.choose_mul (n := n+t+i) (show n ≤ n+t by omega)
  rw [← Nat.choose_symm (show n+t ≤ n+t+i by omega),
    ← Nat.choose_symm (show n ≤ n+t by omega),
    ← Nat.choose_symm (show n ≤ n+t+i by omega),
    show n+t+i-(n+t) = i by omega, show n+t-n=t by omega,
    show n+t+i-n=t+i by omega] at h
  rw [← Nat.add_assoc, mul_comm, ← h, mul_comm]

def series (p n : ℕ) (x : F) : F :=
  ∑ i ∈ range n, (p+i).choose i * (-x)^i

lemma err_eq (hm : k ≤ m) (x : F) (t r : Fin k) :
    err L k m x t r =
    (L+r.val+t.val).choose t.val *
      (((1+x)^(L+r.val+t.val+1))⁻¹ - series (L+r.val+t.val) (m-t.val) x) := by
  simp only [err,Matrix.sub_apply, sheet, of_apply,Matrix.mul_apply,shift,zero_add,add_zero,
    one_pow,inv_one,mul_one,div_eq_mul_inv]
  rw [mul_sub]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun n =>
    (n.choose t.val : F)*(-x)^(n-t.val)*(L+r.val+n).choose n), skip (a := t.val) (by omega)]
  swap
  · intro i hi; rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul,zero_mul]
  rw [series,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := congrArg (fun n : ℕ => (n : F)) (coeff (L+r.val) i t.val)
  push_cast at h
  rw [show t.val+i-t.val = i by omega]
  linear_combination (-x)^i * h

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal
