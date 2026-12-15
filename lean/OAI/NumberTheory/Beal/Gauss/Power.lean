module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Power and limit conveniences for price arguments. -/

public section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

section
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
variable (p : FlexPrice S v) (L : Layout S X) {T : X → K}

theorem real_tpow (hT : T ≠ 0) (n : ℕ) :
    p.real (L.pow n) (tpow T n) = n * p.real L T := by
  simp [tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]

theorem real_smul {c : K} (hc : c ≠ 0) (hT : T ≠ 0) :
    p.real L (c • T) = Real.log (v c) + p.real L T := by
  have h := p.val_smul L c T
  rwa [p.val_eq_real _ (smul_ne_zero hc hT), p.val_eq_real _ hT,
    logBot, ite_eq_right (v.eq_zero.not.mpr hc), ← WithBot.coe_add, WithBot.coe_eq_coe] at h

end

theorem tendsto_log_linear (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd

/-- Regularization: an inequality up to sublinear (here logarithmic) error. -/
theorem le_of_power {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((tendsto_log_linear d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end OAI.NumberTheory.Beal.Gauss
