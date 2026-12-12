module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

/-- Extra digits, as in the paper. -/
def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊

/-- A smaller log-width overhead. -/
def slack (m : ℕ) : ℝ := √(√(log m))

lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _

/-- Credit at the start of step `j`: charge errors from that
step to the increment `credit (j + 1) - credit j`. -/
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)

lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith

/-- Adding a vector/signal of log width `z` costs at most the credit increment. -/
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)

variable {sa : ScaleParams}

/-- Pay one unit of normalized digit losses with a credit increment. -/
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

/-- Log width of output `y`. -/
def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2

/-- Log width for the accumulator `w`. -/
def accWidth (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + slack s.m + credit s.N j

/-- Conditions ensuring that width bounds propagate. -/
structure Fits (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q s.m ≤ accWidth Q s s.m
  step (d : Digit s) :
    exp (accWidth Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q s (d.j + 1))

private lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  scl unfold [extra] only [hc]

private lemma high_polylog (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  scl unfold [slack] only [hc]

private lemma low_polylog (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  scl only [hc]

/-- At large scales the accumulator growth schedule can afford each digit. -/
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [ite_eq_right hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)

lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  scl unfold [extra] only [h, Q.c_pos]

/-- Extra digits pay for the final carry (and any bounded losses). -/
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  scl unfold [slack, extra] only [hv]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
