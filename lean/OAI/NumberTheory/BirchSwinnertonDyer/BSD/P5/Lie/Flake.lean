module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Negligible


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter Ops
open scoped ENNReal

private lemma big_log (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

lemma Negligible.flake {f : ℕ → ℝ≥0∞} (h : Negligible id f) :
    ∀ᶠ n in atTop, f n ≤ flake n := by
  obtain ⟨c,hc,h⟩ := h
  rw [comap_id] at h
  filter_upwards [h, big_log (1 / c)] with n hn hl
  rw [div_le_iff₀ hc] at hl
  refine hn.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  simp only [id_eq]
  linarith only [mul_le_mul_of_nonneg_left hl
    (pow_nonneg (Real.log_natCast_nonneg n) 3)]

namespace Ops

lemma flake_pow_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)^k * flake n ≤ 1 := by
  filter_upwards [big_log k, big_log 1, eventually_gt_atTop 0] with n hl hl' hn
  rw [flake, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_

  rw [show (n : ℝ)^k = Real.exp (k * Real.log n) by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]]
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have h2 : (k : ℝ) ≤ Real.log n ^ 2 := hl.trans (by nlinarith only [hl'])
  linarith only [mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg n)]

lemma flake_mul_trial (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)^k * flake n ≤ trialCost n := by
  filter_upwards [flake_pow_le (k+4), eventually_ge_atTop 2] with n h hn
  rw [trialCost, ENNReal.ofReal_inv_of_pos (by positivity), ← one_div,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have hc : ENNReal.ofReal (((n : ℝ)+1)^2) ≤ (n : ℝ≥0∞)^4 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 4 = 2 * 2 by decide, pow_mul]
    have : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    gcongr
    nlinarith only [this]
  refine le_trans ?_ h
  rw [pow_add, mul_right_comm _ (flake n)]
  gcongr

lemma flake_trial : ∀ᶠ n in atTop, flake n ≤ trialCost n := by
  simpa using flake_mul_trial 0


variable {p : Nat.Primes} {O : Ops p} [O.Laws]
variable {a b : Type} [Finite a] [Finite b] {X : ℕ → Matrix a b O.R}

lemma Cheap.flake_bound (h : O.Cheap id X) :
    ∀ᶠ d in atTop, ∀ᶠ n in atTop, O.cost (X n) (polylog d n) ≤ flake n := by
  obtain ⟨c,g⟩ := h
  refine eventually_atTop.mpr ⟨c, fun d hd => ?_⟩
  have e := event_polylog_mono id hd
  rw [comap_id] at e
  filter_upwards [g.flake,e] with _ hc h
  exact (Laws.cost_mono _ h).trans hc

lemma Tiny.flake_bound (h : O.Tiny id X) :
    ∀ᶠ n in atTop, O.cost (X n) (-n) ≤ flake n := by
  obtain ⟨c,hc,g⟩ := h
  have e := event_linear_sq id 1 hc
  rw [comap_id] at e
  filter_upwards [g.flake,e] with n h hn
  refine le_trans (Laws.cost_mono _ ?_) h
  simpa using neg_le_neg hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
