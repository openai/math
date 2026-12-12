module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P

theorem Kcom_horizontal :
    -p.W * P 0 ≤ p.Kcom.support P := by
  rw [mul_comm]
  simpa using (coords P (K := p.Kcom) (-p.W) 0 (Cell.mem_hull (by simp [common])))

theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))

theorem Kin_diagonal :
    p.W * (P 0 + P 1) ≤ p.Kin.support P := by
  rw [mul_comm, add_mul]
  exact coords P _ _ (Cell.mem_hull (by simp [Kinsites, K0sites]))

theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))

theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)

/-! ### Gap separation -/

private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]

variable {P}

theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  pulse_bound p [h]

theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)

theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)

theorem Kin_slope (h : p.eta ≤ P 0) (hI : p.Kin.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : P 0 / 2 ≤ P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ 1 / 2 := by pulse_bound p
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.Kin_diagonal P).trans hI)
  exact (not_le_of_gt (show p.B ^ 4 < p.W * (P 0 / 2) by pulse_bound p [h])) this

/-- At most one of the two gap packets can have small support. -/
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
