module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic

import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- An exponent for the resulting digit. -/
def D (C : ℕ) : ℕ := 100 * (C + 1)

/-- Choice of slack parameter and numerical hypotheses. -/
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)

private def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊

private lemma slack_ok (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  scl (deepen := 2) unfold [slack] only [sa.J_large, Q.c_pos]

private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  scl (deepen := 3) unfold [D]

lemma eventually_size (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

/-- Instantiate clock parameters for any seed scale `M` within bounds. -/
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le

local notation "p" => sz.params lo hi

/-- All denominators can be cleared by β at the digit index. -/
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    (p).r * (p).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * ((p).r * (p).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.B_small, sz.q_large, sz.q_le]
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)

lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ (p).B ^ 3) :
    nw * (n * (nb * (p).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  scl (deepen := 2) only [sz.q_large, sz.q_le, sz.poly_le, sz.m_le, hw, hb,
    d.R_upper, d.R_pos]

/-- Width after summing over bits and scaling (exp B allowance for the number of bits). -/
lemma width_packet (j : ℕ) :
    j * Q.c - (p).d * ((p).r * Q.c) + ((p).d + 1) * Q.C +
      ((((p).B : ℝ) ^ 2 + Job.widthGoal p ((p).r * Q.c)) + (p).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - ((p).B : ℝ)
  have h :
      ((p).d + 1) * Q.C + ((p).B : ℝ) ^ 2 + 2 * ((p).B : ℝ) +
          (p).m * ((p).B : ℝ) ^ 200 ≤ (p).m * ((p).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.q_large, sz.q_le, sz.c_lower, sz.C_le, s.m_ge]
  unfold Job.widthGoal
  linear_combination h

end

lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  scl only [sz.q_large, sz.q_le]

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
