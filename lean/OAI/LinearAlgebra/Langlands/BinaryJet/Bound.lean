module

public import OAI.LinearAlgebra.Langlands.BinaryJet.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Archimedean bounds for binary jet matrices

In degree d, order-m Taylor rows with basis vectors bounded by H (resp. m-th
derivatives at a vector bounded by H) have coefficient bound H^d (resp. H^(d-m))
times the binomial coefficient.
-/

namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Polynomial

variable {d : ℕ} {x y : ℝ} {a b : ℂ}

private lemma uniform (x y : ℝ) (m : I d) (j : I d) :
    (∑ i : I m, y ^ (m.val-i.val) * y ^ i.val * der d m x x i j) =
    y ^ m.val * term x d m := by
  let A : M ℝ := Matrix.of fun i _ => if i = 0 then x else y
  have : col A j = lin A 0 ^ d := by
    rw [col, show lin A 1 = lin A 0 from rfl, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h := coeff_col A m j
  rw [this, coeff_lin_pow] at h
  exact h.symm

private lemma term_nn (hx : 0 ≤ x) (n m : ℕ) : 0 ≤ term x n m := by
  unfold term
  positivity

private lemma term_le (ha : ‖a‖ ≤ x) (n m : ℕ) : ‖term a n m‖ ≤ term x n m := by
  rw [term, norm_mul, norm_pow, Complex.norm_natCast, term]
  gcongr

private lemma der_nn (hx : 0 ≤ x) (m) (i) (j : I d) :
    0 ≤ der d m x x i j := mul_nonneg (term_nn hx ..) (term_nn hx ..)

private lemma der_le (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ x) (m) (i) (j : I d) :
    ‖der d m a b i j‖ ≤ der d m x x i j := by
  simp only [der, Matrix.of_apply, norm_mul]
  exact mul_le_mul (term_le ha ..) (term_le hb ..) (norm_nonneg _)
    (term_nn ((norm_nonneg _).trans ha) ..)

public lemma norm_der_le (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ x) (m : I d) (i) (j : I d) :
    ‖der d m a b i j‖ ≤ x ^ (d-m.val) * d.choose m := by
  apply (der_le ha hb ..).trans
  have e := uniform x 1 m j
  simp only [one_pow, one_mul, term] at e
  rw [← e]
  exact Finset.single_le_sum (fun k _ => der_nn ((norm_nonneg _).trans ha) m k j)
    (Finset.mem_univ _)

public lemma norm_sym_le (A : M ℂ) (h : ∀ i j, ‖A i j‖ ≤ x) (m j : I d) :
    ‖sym d A m j‖ ≤ x ^ d * d.choose m := by
  have e : x ^ m.val * term x d m = x ^ d * d.choose m := by
    rw [term, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [sym, Matrix.of_apply, coeff_col, ← e, ← uniform x x m j]
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hx := (norm_nonneg _).trans (h 0 0)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h ..) _)
    (pow_le_pow_left₀ (norm_nonneg _) (h ..) _) (by positivity) (by positivity))
    (der_le (h ..) (h ..) ..) (norm_nonneg _) (by positivity)

public lemma choose_le (m : I d) (t : ℝ) :
    (d.choose m : ℝ) ≤ Real.exp (d * Real.exp (-t) + m.val * t) := by
  rw [Real.exp_add, ← div_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, Real.exp_nat_mul,
    div_eq_mul_inv, ← inv_pow, ← Real.exp_neg]
  calc
    _ = Real.exp (-t) ^ m.val * 1 ^ (d-m.val) * d.choose m := by ring
    _ ≤ (Real.exp (-t) + 1) ^ d := by
      rw [add_pow]
      exact Finset.single_le_sum
        (f := fun k => Real.exp (-t) ^ k * 1 ^ (d-k) * d.choose k)
        (fun _ _ => by positivity) (Finset.mem_range.mpr m.isLt)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

end OAI.LinearAlgebra.Langlands.BinaryJet
