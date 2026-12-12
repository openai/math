module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma q_pos : 0 < P.q := P.prime_q.pos

lemma q_one_lt : 1 < P.q := P.prime_q.one_lt

lemma c_pos : 0 < P.c :=
  div_pos (Real.log_pos (by exact_mod_cast P.q_one_lt))
    (by exact_mod_cast Module.finrank_pos)

lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x

lemma width_repOne (x) : WidthLE (P.repOne x) (P.c + P.C) := by
  unfold repOne
  exact (P.width_rep 1 _).mono (by simp)

lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j

lemma width_α : WidthLE P.α (P.c + P.C) :=
  (P.width_β 1).mono (by simp)

lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ

lemma span_α : Ideal.span {P.α} = P.p.asIdeal := by
  rw [α, P.span_β, pow_one]

lemma β_ne_zero (j) : P.β j ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, P.span_β]
  exact pow_ne_zero _ P.p.ne_bot

lemma α_ne_zero : P.α ≠ 0 := P.β_ne_zero _

lemma β_dvd_β {i j : ℕ} (h : i ≤ j) : P.β i ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, P.span_β, P.span_β]
  exact Ideal.pow_le_pow_right h

lemma α_dvd_β {j : ℕ} (h : 0 < j) : P.α ∣ P.β j := P.β_dvd_β h

lemma β_pow_dvd_β {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
    P.span_β, P.span_β, ← pow_mul]
  exact Ideal.pow_le_pow_right h

lemma α_pow_dvd_β {j t : ℕ} (h : t ≤ j) : P.α ^ t ∣ P.β j :=
  P.β_pow_dvd_β (by simpa using h)

/-! ### Exact division by generator powers -/

open Classical in
/-- Division by `β_i ^ t`, exact for divisible inputs (zero otherwise). -/
def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0

lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dite_eq_left h]
  exact (Classical.choose_spec h).symm

/-- A width bound after division by a generator power.
If division wasn't exact, the result holds trivially since the function returned zero. -/
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dite_eq_right hd]
    exact WidthLE.zero

/-- Division by `β_j`, exact for divisible inputs (zero otherwise). -/
def div (j : ℕ) (x : 𝓞 K) : 𝓞 K :=
  P.divPow j 1 x

lemma mul_div {j} {x} (h : P.β j ∣ x) :
    P.β j * P.div j x = x := by
  simpa [div] using P.mul_divPow (i := j) (t := 1) (x := x) (by simpa)

lemma div_mul {j} {x} (h : P.β j ∣ x) :
    P.div j x * P.β j = x := by rw [mul_comm, P.mul_div h]

lemma width_div (j) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.div j x) (h - j * P.c + P.C) := by
  exact (P.width_divPow j 1 hx).mono (by push_cast; exact le_of_eq (by ring))

/-- Integral quotient `β_j / β_i ^ t` (for `i*t ≤ j`). -/
def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.β j)

lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.β j :=
  P.mul_divPow (P.β_pow_dvd_β h)

lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.β j := by rw [mul_comm, P.mul_quotPow h]

lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_β j)).mono (le_of_eq (by ring))

/-- Integral quotient `β_j / β_i` (for `i ≤ j`). -/
def quot (j i : ℕ) : 𝓞 K :=
  P.div i (P.β j)

lemma mul_quot {i j} (h : i ≤ j) :
    P.β i * P.quot j i = P.β j :=
  P.mul_div (P.β_dvd_β h)

lemma quot_mul {i j} (h : i ≤ j) :
    P.quot j i * P.β i = P.β j := by rw [mul_comm, P.mul_quot h]

lemma width_quot (j i) : WidthLE (P.quot j i) (j * P.c - i * P.c + 2 * P.C) :=
  (P.width_div i (P.width_β j)).mono (le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
