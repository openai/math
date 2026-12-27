module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Consts
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ZetaValues

/-!
Archimedean interpretation by the Bernoulli Fourier series.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Split Complex

private lemma value {N t : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (ht : 2 ≤ t)
    {x r : ℝ} (hx : x ∈ Set.Icc 0 1) {a : ℂ} (ha : ‖a‖ = 2)
    (h : ∀ n : ℕ, fourier n (x : UnitAddCircle) + (-1 : ℂ)^t * fourier (-n) (x : UnitAddCircle)
      = a * χ n)
    (hr : r = -(bernoulliFun t x / t.factorial)) :
    ‖r‖ = 2 * ‖χ.LFunction t‖ / (2*Real.pi)^t := by
  have e : (2 * Real.pi * I)^t * r = a * χ.LFunction t := by
    have hf := (hasSum_one_div_nat_pow_mul_fourier ht hx).tsum_eq
    rw [χ.LFunction_eq_LSeries (by simpa using (show (1:ℝ) < t by exact_mod_cast ht)),
      LSeries, ← tsum_mul_left, hr, ofReal_neg, ofReal_div, ofReal_natCast, mul_neg, ← neg_mul,
      mul_div_left_comm, mul_comm _ (_ / _), ← hf]
    refine tsum_congr fun n => ?_
    rw [h, LSeries.term_def]
    split
    · subst n; simp [show t ≠ 0 by omega]
    · rw [cpow_natCast]
      ring
  rw [eq_div_iff (by positivity), mul_comm ‖r‖]
  simpa [norm_mul, norm_pow, ha, abs_of_pos Real.pi_pos] using congrArg norm e

public lemma value_even (t : ℕ) (ht : 2 ≤ t) (he : Even t) :
    ‖(archValue false t : ℝ)‖ =
      2 * ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) t‖ / (2*Real.pi)^t := by
  refine value _ ht (x := 0) (a := 2) (by norm_num) (by simp) (fun n => ?_) ?_
  · rw [he.neg_one_pow, show (n : ZMod 1) = 1 from Subsingleton.elim .., map_one]
    norm_num [fourier_coe_apply]
  · simp [archValue, bernoulliFun_eval_zero]

private lemma gauss (n : ℕ) :
    let y := ((1/4:ℝ) : UnitAddCircle)
    fourier n y - fourier (-n) y = 2 * I * ZMod.χ₄ n := by
  dsimp only
  have e : fourier n ((1/4:ℝ) : UnitAddCircle) = I^n := by
    rw [fourier_coe_apply]
    push_cast
    refine Eq.trans (congrArg exp ?_) (Eq.trans (exp_nat_mul (Real.pi / 2 * I) n) ?_)
    · ring
    · rw [exp_pi_div_two_mul_I]
  rw [fourier_neg, e, pow_eq_pow_mod n I_pow_four,
    ← ZMod.natCast_mod n 4]
  have := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases n % 4
  all_goals norm_num [I_pow_three]
  all_goals ring

private lemma eval_q (t : ℕ) (q : ℚ) :
    (((Polynomial.bernoulli t).eval q : ℚ) : ℝ) = bernoulliFun t q :=
  (Polynomial.eval_map_apply (algebraMap ℚ ℝ) q).symm

public lemma value_odd (t : ℕ) (ht : 2 ≤ t) (ho : Odd t) :
    ‖(archValue true t : ℝ)‖ =
      2 * ‖DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) t‖ /
        (2*Real.pi)^t := by
  refine value _ ht (x := 1/4) (a := 2*I) (by norm_num) (by simp) (fun n => ?_) ?_
  · rw [ho.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
    exact gauss n
  · rw [archValue, _root_.ite_eq_left rfl]
    push_cast
    rw [eval_q, eval_q]
    push_cast
    rw [show (3/4:ℝ) = 1 - 1/4 by norm_num, bernoulliFun_eval_one_sub, ho.neg_one_pow]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
