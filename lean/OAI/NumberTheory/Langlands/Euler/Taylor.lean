module

public import OAI.NumberTheory.Langlands.Euler.Chain
public import OAI.NumberTheory.Langlands.Euler.Degree
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Translation invariance and Taylor formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {σ k : Type*} [Finite σ]

lemma eval_diff_dir_pow [CommSemiring k] (x v : σ → k) (n : ℕ) (p : MvPolynomial σ k) :
    eval x (diff (dir v ^ n) p) = n.factorial * (line x v p).coeff n := by
  have h := Polynomial.coeff_iterate_derivative (k := n) (line x v p) 0
  rwa [iterate_derivative_line, Polynomial.coeff_zero_eq_eval_zero, eval_line, zero_smul,
    add_zero, zero_add, Nat.descFactorial_self, nsmul_eq_mul] at h

lemma diff_dir_pow_eq_zero [CommRing k] [IsDomain k] [Infinite k]
    (v : σ → k) {p : MvPolynomial σ k} {n : ℕ} (h : p.totalDegree < n) :
    diff (dir v ^ n) p = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_diff_dir_pow, Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_line_le ..).trans_lt h), mul_zero, map_zero]

variable [Field k] [CharZero k]

lemma coeff_line (x v : σ → k) (p : MvPolynomial σ k) (n : ℕ) :
    (line x v p).coeff n = (n.factorial : k)⁻¹ * eval x (diff (dir v ^ n) p) := by
  rw [eval_diff_dir_pow, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Taylor formula for translation. -/
theorem shiftBy_eq_sum (v : σ → k) {p : MvPolynomial σ k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    shiftBy v p =
      ∑ n ∈ Finset.range (d + 1), (n.factorial : k)⁻¹ • diff (dir v ^ n) p := by
  refine MvPolynomial.funext fun x => ?_
  have h : (line x v p).natDegree < d + 1 :=
    Nat.lt_succ_of_le ((natDegree_line_le ..).trans hp)
  simpa only [eval_shiftBy, map_sum, eval_smul, smul_eq_mul, eval_line, one_smul, one_pow,
    mul_one, coeff_line, add_comm v x] using Polynomial.eval_eq_sum_range' h 1

omit [Finite σ] in
lemma line_const_of_shiftBy {v : σ → k} {p : MvPolynomial σ k}
    (h : shiftBy v p = p) (x : σ → k) :
    line x v p = Polynomial.C (eval x p) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_C, eval_line, Nat.cast_smul_eq_nsmul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, add_comm _ v, ← eval_shiftBy, h, ih]

lemma line_const_of_diff_dir {v : σ → k} {p : MvPolynomial σ k}
    (h : diff (dir v) p = 0) (x : σ → k) :
    line x v p = Polynomial.C (eval x p) := by
  have hh : Polynomial.derivative (line x v p) = 0 := by rw [derivative_line, h, map_zero]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using Polynomial.eq_C_of_derivative_eq_zero hh

theorem shiftBy_eq_iff (v : σ → k) (p : MvPolynomial σ k) :
    shiftBy v p = p ↔ diff (dir v) p = 0 := by
  constructor
  · intro h
    refine MvPolynomial.funext fun x => ?_
    simpa [line_const_of_shiftBy h] using eval_diff_dir_pow x v 1 p
  · intro h
    refine MvPolynomial.funext fun x => ?_
    rw [eval_shiftBy, add_comm]
    simpa [line_const_of_diff_dir h] using (eval_line x v p 1).symm

end OAI.NumberTheory.Langlands.Euler
