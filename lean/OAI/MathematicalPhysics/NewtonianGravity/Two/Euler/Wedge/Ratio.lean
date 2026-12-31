module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Force
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Real Set Wall Filter
open scoped Topology

variable (m : Wedge)

theorem ratio_other (D : Wall) : m.ratio D.other = (m.ratio D)⁻¹ := by
  rw [ratio, other_other, ratio, inv_div]

/-- Left side of (euler-ratio). -/
noncomputable def residual (D : Wall) (q : ℝ) :=
  m 1 * (1 - q ^ 3) +
  m.mass D.other * (1 + q * (1 - q ^ 2 / (1 + q) ^ 2)) -
  m.mass D * (q ^ 3 + q ^ 2 * (1 - 1 / (1 + q) ^ 2))

namespace Pos
variable {m : Wedge} (hm : m.Pos)
include hm

/-! ## Ratio -/

theorem gap_theta_pos (D : Wall) : 0 < m.gap D (m.theta A) :=
  hm.gap_pos D (hm.theta_mem A)

theorem ratio_pos (D : Wall) : 0 < m.ratio D :=
  div_pos (hm.gap_theta_pos _) (hm.gap_theta_pos _)

theorem ratio_gap (D : Wall) :
    m.ratio D * m.gap D.other (m.theta A) = m.gap D (m.theta A) :=
  div_mul_cancel₀ _ (hm.gap_theta_pos _).ne'

theorem analyticAt_ratio (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.ratio D) m := by
  have bin (W : Wall) := (hm.analyticAt_gap W _).comp_of_eq
    (analyticAt_id.prod (hm.analyticAt_theta A)) rfl
  exact (bin D).div (bin D.other) (hm.gap_theta_pos _).ne'

/-- The two gap equations in units of the second gap. -/
theorem normalized_gaps (D : Wall) :
    let q := m.ratio D
    let Λ := m.star * m.gap D.other (m.theta A) ^ 3
    Λ * q = (m 1 + m.mass D.other) / q ^ 2 -
      m.mass D * (1 - 1 / (1 + q) ^ 2) ∧
    Λ = m 1 + m.mass D -
      m.mass D.other * (1 / q ^ 2 - 1 / (1 + q) ^ 2) := by
  let x := m.gap D (m.theta A)
  let y := m.gap D.other (m.theta A)
  let z := m.span (m.theta A)
  let q := m.ratio D
  have xy : q * y = x := hm.ratio_gap D
  have zy : (1 + q) * y = z := by
    rw [add_mul, one_mul, xy, add_comm]; exact (m.span_eq D _).symm
  have ny : y ^ 2 ≠ 0 := pow_ne_zero _ (hm.gap_theta_pos _).ne'
  have scale {g a t : ℝ} (h : t * y = g) :
      a / g ^ 2 * y ^ 2 = a / t ^ 2 := by
    rw [← h, mul_pow, ← div_div, div_mul_cancel₀ _ ny]
  dsimp only
  constructor
  · have e : m.star * y ^ 3 * q = m.star * m.gap D (m.theta A) * y ^ 2 := by
      change _ = _ * x * _
      rw [← xy, pow_succ y 2]; ac_rfl
    rw [e, hm.gap_euler D, sub_mul, scale xy, mul_assoc, sub_mul, div_mul_cancel₀ _ ny,
      scale zy]
  · rw [pow_succ', ← mul_assoc, hm.gap_euler, other_other, sub_mul, div_mul_cancel₀ _ ny,
      mul_assoc, sub_mul, scale xy, scale zy]

theorem ratio_eqn (D : Wall) : m.residual D (m.ratio D) = 0 := by
  obtain ⟨g, h⟩ := hm.normalized_gaps D
  rw [h] at g
  unfold residual
  let q := m.ratio D
  have iq : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (hm.ratio_pos D).ne')
  -- residual = - q² * g + [b+c+cq] * (1-q²/q²)
  linear_combination - (m.ratio D ^ 2) * g -
    (m 1 + m.mass D.other + m.mass D.other * m.ratio D) * iq

omit hm in
private theorem res_div (D : Wall) {q : ℝ} (hq : q ≠ 0) :
    m.residual D q / q =
      m 1 * (q⁻¹ - q ^ 2) +
      m.mass D.other * (q⁻¹ + (1 - (q / (1 + q)) ^ 2)) -
      m.mass D * (q ^ 2 + q * (1 - 1 / (1 + q) ^ 2)) := by
  rw [div_eq_iff hq, div_pow, sub_mul, add_mul, mul_assoc, sub_mul,
    inv_mul_cancel₀ hq, mul_assoc, add_mul _ _ q, inv_mul_cancel₀ hq, residual]
  ring

omit hm in
private theorem bracket {q : ℝ} (hq : 0 < q) : 0 < 1 - 1 / (1 + q) ^ 2 :=
  sub_pos.mpr <| (div_lt_one (pow_pos (add_pos zero_lt_one hq) _)).mpr
    (one_lt_pow₀ (lt_add_of_pos_right _ hq) (by decide))

theorem strictAntiOn_residual_div (D : Wall) :
    StrictAntiOn (fun q => m.residual D q / q) (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  have xp := add_pos zero_lt_one hx
  have yp := add_pos zero_lt_one hy
  have frac : x / (1 + x) < y / (1 + y) := by
    rw [div_lt_div_iff₀ xp yp, mul_add, mul_one, mul_add, mul_one, mul_comm x]
    exact add_lt_add_left h _
  have inv := (inv_lt_inv₀ hy hx).mpr h
  have pow : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ h hx.le (by decide)
  have shift : (1 + x) ^ 2 < (1 + y) ^ 2 :=
    pow_lt_pow_left₀ (add_lt_add_right h _) xp.le (by decide)
  dsimp only
  rw [res_div D hy.ne', res_div D hx.ne']
  refine sub_lt_sub (add_lt_add
    (mul_lt_mul_of_pos_left (sub_lt_sub inv pow) (hm 1))
    (mul_lt_mul_of_pos_left (add_lt_add inv (sub_lt_sub_left ?_ _)) (hm.mass_pos _)))
    (mul_lt_mul_of_pos_left (add_lt_add pow ?_) (hm.mass_pos _))
  · exact pow_lt_pow_left₀ frac (div_pos hx xp).le (by decide)
  · exact mul_lt_mul'' h
      (sub_lt_sub_left (one_div_lt_one_div_of_lt (pow_pos xp _) shift) _) hx.le (bracket hx).le

theorem residual_eq_zero_iff (D : Wall) {q : ℝ} (hq : 0 < q) :
    m.residual D q = 0 ↔ q = m.ratio D := by
  constructor
  · intro he
    refine (hm.strictAntiOn_residual_div D).injOn hq (hm.ratio_pos D) ?_
    rw [he, hm.ratio_eqn, zero_div, zero_div]
  · rintro rfl
    exact hm.ratio_eqn D

theorem ratio_le_one_iff (D : Wall) :
    m.ratio D ≤ 1 ↔ m.mass D.other ≤ m.mass D := by
  have one : m.residual D 1 = (m.mass D.other - m.mass D) * (7 / 4) := by
    unfold residual
    ring
  rw [← (hm.strictAntiOn_residual_div D).le_iff_ge (zero_lt_one' ℝ) (hm.ratio_pos D),
    hm.ratio_eqn, zero_div, div_one, one,
    sub_mul, sub_nonpos, mul_le_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 7 / 4)]

theorem one_le_ratio_iff (D : Wall) :
    1 ≤ m.ratio D ↔ m.mass D ≤ m.mass D.other := by
  have h := hm.ratio_le_one_iff D.other
  rwa [other_other, ratio_other, inv_le_one₀ (hm.ratio_pos D)] at h

theorem ratio_lt (D : Wall) : m.ratio D < 1 + m.mass D.other / m 1 := by
  let q := 1 + m.mass D.other / m 1
  have gt : 1 < q := lt_add_of_pos_right _ (div_pos (hm.mass_pos _) (hm 1))
  have qp := zero_lt_one.trans gt
  have sign : m.residual D q < 0 := calc
    _ < m 1 * (1 - q ^ 3) + m.mass D.other * (1 + q) := by
      refine lt_of_lt_of_le (sub_lt_self _ (mul_pos (hm.mass_pos D)
        (add_pos (pow_pos qp _) (mul_pos (pow_pos qp _) (bracket qp))))) ?_
      have pos := add_pos zero_lt_one qp
      exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
        (add_le_add le_rfl <| mul_le_of_le_one_right qp.le <| sub_le_self _
          (div_pos (pow_pos qp _) (pow_pos pos _)).le) (hm.mass_pos _).le
    _ = m 1 * q ^ 2 * (1 - q) := by
      have e : m.mass D.other = m 1 * (q - 1) := by
        rw [show q - 1 = _ from add_sub_cancel_left _ _, mul_div_cancel₀ _ (hm 1).ne']
      rw [e]
      ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos (hm 1) (pow_pos qp _)) (sub_neg.mpr gt)
  apply ((hm.strictAntiOn_residual_div D).lt_iff_gt qp (hm.ratio_pos D)).mp
  rw [hm.ratio_eqn, zero_div]
  exact div_neg_of_neg_of_pos sign qp

theorem sin_theta (D : Wall) :
    sin (m.theta D) = m.gap D (m.theta A) * √(m.mu D) := by
  rw [gap, ang_theta, div_mul_cancel₀ _ (hm.sqrt_mu_pos D).ne']

theorem cos_theta (D : Wall) :
    cos (m.theta D) =
      (m.gap D.other (m.theta A) *
        ((m 1 + m.mass D.other * (1 + m.ratio D)) / (m 1 + m.mass D.other))) *
        √(m.muOut D) := by
  rw [← div_eq_iff (hm.sqrt_muOut_pos D).ne', ← m.ang_theta D, hm.cos_div D,
    ← hm.ratio_gap D, mul_add (m.mass D.other), mul_one, ← add_assoc, add_div,
    div_self (hm.pair_pos D.other).ne']
  ring

private theorem root_eq (D : Wall) :
    √(m 1 * m.mass D.other * m.total / m.mass D) =
      √(m.mu D) * (m 1 + m.mass D.other) / √(m.muOut D) := by
  have e : m 1 * m.mass D.other * m.total / m.mass D =
      m.mu D * (m 1 + m.mass D.other) ^ 2 / m.muOut D := by
    rw [mu, muOut, sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ (hm.pair_pos _).ne',
      div_div_eq_mul_div, mul_right_comm _ (_ + _) m.total,
      mul_div_mul_right _ _ (hm.pair_pos _).ne']
  rw [e, sqrt_div (mul_nonneg (hm.mu_pos D).le (sq_nonneg _)), sqrt_mul (hm.mu_pos D).le,
    sqrt_sq (hm.pair_pos _).le]

theorem tan_theta (D : Wall) :
    tan (m.theta D) = m.ratio D * √(m 1 * m.mass D.other * m.total / m.mass D) /
      (m 1 + m.mass D.other * (1 + m.ratio D)) := by
  rw [tan_eq_sin_div_cos, hm.sin_theta, hm.cos_theta, ← hm.ratio_gap D,
    hm.root_eq, mul_comm (m.ratio D), mul_assoc, mul_assoc (m.gap _ _) (_ / _),
    mul_div_mul_left _ _ (hm.gap_theta_pos _).ne',
    div_mul_eq_mul_div, div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-! ## The Euler exponent -/

private theorem excess (D : Wall) :
    let q := m.ratio D
    (m 1 + m.mass D.other) / m.gap D (m.theta A) ^ 3 - m.star =
      (m.mass D * ((2 + q) / (1 + q) ^ 2)) / m.gap D.other (m.theta A) ^ 3 := by
  dsimp only
  let q := m.ratio D
  have qp := hm.ratio_pos D
  have br : 1 - 1 / (1 + q) ^ 2 = ((2 + q) / (1 + q) ^ 2) * q := by
    rw [one_sub_div (pow_pos (add_pos zero_lt_one qp) _).ne', div_mul_eq_mul_div]
    ring
  rw [← hm.ratio_gap D, mul_pow, ← div_div, eq_div_iff (pow_pos (hm.gap_theta_pos _) _).ne',
    sub_mul, div_mul_cancel₀ _ (pow_pos (hm.gap_theta_pos _) _).ne', pow_succ (m.ratio D) 2,
    ← div_div]
  apply sub_eq_of_eq_add
  rw [div_eq_iff qp.ne', add_mul, (hm.normalized_gaps D).1, br, ← mul_assoc]
  exact (add_sub_cancel _ _).symm

private theorem pair_gt (D : Wall) :
    m.star < (m 1 + m.mass D.other) / m.gap D (m.theta A) ^ 3 := by
  rw [← sub_pos, hm.excess]
  have qp := hm.ratio_pos D
  exact div_pos (mul_pos (hm.mass_pos D) (div_pos (add_pos zero_lt_two qp)
    (pow_pos (add_pos zero_lt_one qp) _))) (pow_pos (hm.gap_theta_pos _) _)

private theorem other_pair_gt (D : Wall) :
    m.star < (m 1 + m.mass D) / m.gap D.other (m.theta A) ^ 3 := by
  simpa only [other_other] using hm.pair_gt D.other

private theorem nu_gt_pair (D : Wall) :
    (m 1 + m.mass D.other) / m.gap D (m.theta A) ^ 3 < m.nu * m.star := by
  rw [← add_lt_add_iff_left m.star, ← one_add_mul, hm.trace D, add_comm m.star]
  refine (add_lt_add_right (hm.other_pair_gt D) _).trans ?_
  exact lt_add_of_pos_right _ (div_pos (add_pos (hm.mass_pos _) (hm.mass_pos _))
    (pow_pos (hm.span_pos (Ioo_subset_Icc_self (hm.theta_mem A))) _))

theorem one_lt_nu : 1 < m.nu := by
  rw [← mul_lt_mul_iff_of_pos_right hm.star_pos, one_mul]
  exact (hm.pair_gt A).trans (hm.nu_gt_pair A)

omit hm in
private theorem coeff_lb {q : ℝ} (qp : 0 < q) (ql : q ≤ 1) :
    3 / 4 ≤ (2 + q) / (1 + q) ^ 2 := by
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (pow_pos (add_pos zero_lt_one qp) _)]
  have h : 0 ≤ (1 - q) * (5 + 3 * q) :=
    mul_nonneg (sub_nonneg.mpr ql) (by positivity)
  linear_combination h

theorem nu_lb (D : Wall) (hb : m 1 ≤ m.mass D) (hc : m.mass D.other ≤ m.mass D) :
    11 / 8 ≤ m.nu := by
  rw [← mul_le_mul_iff_of_pos_right hm.star_pos]
  refine le_trans ?_ (hm.nu_gt_pair D).le
  rw [← sub_le_sub_iff_right m.star, hm.excess]
  calc
    _ = m.star * (3 / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm.other_pair_gt D).le (by norm_num)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (pow_pos (hm.gap_theta_pos _) _).le
      calc
        _ ≤ (m.mass D + m.mass D) * (3 / 8) :=
          mul_le_mul_of_nonneg_right (add_le_add hb le_rfl) (by norm_num)
        _ = m.mass D * (3 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (coeff_lb (hm.ratio_pos D) ((hm.ratio_le_one_iff D).mpr hc)) (hm.mass_pos D).le

/-! ## The constant d -/

theorem d_pos (D : Wall) : 0 < m.d D :=
  sqrt_pos.2 (div_pos (hm.H_pos D hm.zero_mem_slope) (mul_pos hm.star_pos (hm.cos_theta_pos D)))

theorem d_sq (D : Wall) :
    m.d D ^ 2 = m.H D 0 / (m.star * cos (m.theta D)) :=
  sq_sqrt (div_pos (hm.H_pos D hm.zero_mem_slope) (mul_pos hm.star_pos (hm.cos_theta_pos D))).le

theorem d_lt_cos (D : Wall) : m.d D < cos (m.theta D) := by
  have h := hm.strictMonoOn_H D hm.zero_mem_slope
    (Ioo_subset_Ico_self (hm.tan_mem (hm.theta_mem D))) (hm.tan_theta_pos D)
  rw [← sq_lt_sq₀ (hm.d_pos D).le (hm.cos_theta_pos D).le, hm.d_sq,
    div_lt_iff₀ (mul_pos hm.star_pos (hm.cos_theta_pos D)), mul_left_comm,
    ← pow_succ, ← hm.H_euler]
  exact h

private theorem pair_potential (D : Wall) :
    sin (m.theta D) ^ 2 * m.star <
      m 1 * m.mass D.other / m.gap D (m.theta A) := by
  have h := hm.strictAntiOn_K D hm.zero_mem_slope
    (Ioo_subset_Ico_self (hm.tan_mem (hm.theta_mem D))) (hm.tan_theta_pos D)
  rw [div_gap, ang_theta, ← m.K_zero, lt_div_iff₀ (hm.sin_theta_pos D),
    mul_comm _ m.star, mul_assoc, ← pow_succ, ← hm.K_euler]
  exact h

omit hm in
private theorem ratio_bound_aux {b c q : ℝ} (hb : 0 < b) (hc : 0 < c) (h : q < 1 + c / b) :
    b * ((b + c * (1 + q)) / (b + c)) < b + c := by
  rw [one_add_div hb.ne', lt_div_iff₀ hb] at h
  rw [← mul_div_assoc, div_lt_iff₀ (add_pos hb hc)]
  linear_combination c * h

theorem sin_lt_d (D : Wall) : sin (m.theta D.other) < m.d D := by
  rw [← sq_lt_sq₀ (hm.sin_theta_pos D.other).le (hm.d_pos D).le, hm.d_sq, mul_comm m.star,
    ← div_div, lt_div_iff₀ hm.star_pos]
  refine (hm.pair_potential D.other).trans ?_
  rw [other_other, div_lt_div_iff₀ (hm.gap_theta_pos _) (hm.cos_theta_pos D),
    hm.cos_theta, H_zero]
  let r := m.mass D * m.gap D.other (m.theta A) * √(m.muOut D)
  have rpos : 0 < r := mul_pos (mul_pos (hm.mass_pos D) (hm.gap_theta_pos _))
    (hm.sqrt_muOut_pos D)
  convert mul_lt_mul_of_pos_left
    (ratio_bound_aux (hm 1) (hm.mass_pos D.other) (hm.ratio_lt D)) rpos using 1 <;>
    dsimp only [r] <;> ac_rfl

/-! ## Large middle mass -/

private theorem cosine_bound (h : 5 * m 0 ≤ m 1) : cos m.alpha ≤ 5 / 12 := by
  have h₁ : m 0 / (m 0 + m 1) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (add_pos (hm 0) (hm 1)) (by norm_num : (0 : ℝ) < 6)]
    linear_combination h
  have h₂ : m 2 / (m 1 + m 2) ≤ 1 :=
    (div_le_one (add_pos (hm 1) (hm 2))).mpr (show m 2 ≤ _ from le_add_of_nonneg_left (hm 1).le)
  rw [hm.cos_alpha, ← div_mul_div_comm]
  exact sqrt_le_iff.mpr ⟨by norm_num, (mul_le_mul h₁ h₂
    (div_pos (hm 2) (add_pos (hm 1) (hm 2))).le (by norm_num)).trans (by norm_num)⟩

private theorem alpha_bound (h : 5 * m 0 ≤ m 1) : 8 * π < 23 * m.alpha := by
  -- cos α ≤ 5/12 implies α ≥ π/3 + 1/12
  have c := hm.cosine_bound h
  have p : π / 3 ∈ Icc 0 π :=
    ⟨by positivity, div_le_self pi_pos.le (by norm_num)⟩
  have a : m.alpha ∈ Icc 0 π :=
    ⟨hm.alpha_pos.le, (hm.alpha_lt.trans (half_lt_self pi_pos)).le⟩
  have gt : π / 3 < m.alpha := (strictAntiOn_cos.lt_iff_gt a p).mp
    (c.trans_lt (by rw [cos_pi_div_three]; norm_num))
  have l := (le_abs_self _).trans (abs_cos_sub_cos_le (π / 3) m.alpha)
  rw [cos_pi_div_three, abs_of_neg (sub_neg.mpr gt)] at l
  linarith only [l, c, pi_le_four]

private theorem mu_bound (h : 5 * m 0 ≤ m 1) (h' : m 1 ≤ m 2) :
    √(m.mu B) ≤ (3 / 5) * √(m.mu A) := by
  have b := hm 1
  have lo : m 1 / 2 ≤ m.mu A := by
    rw [mu, div_le_div_iff₀ zero_lt_two (hm.pair_pos _)]
    change m 1 * (m 1 + m 2) ≤ m 1 * m 2 * 2
    linear_combination m 1 * h'
  have hi : m.mu B ≤ m 1 / 6 := by
    rw [mu, div_le_div_iff₀ (hm.pair_pos _) (by norm_num : (0 : ℝ) < 6)]
    change m 1 * m 0 * 6 ≤ m 1 * (m 1 + m 0)
    linear_combination m 1 * h
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (hm.mu_pos A).le]
  linarith only [b, lo, hi]

private theorem sine_bound (h : 5 * m 0 ≤ m 1) (h' : m 1 ≤ m 2) :
    sin (m.theta B) ≤ (3 / 5) * sin (m.theta A) := by
  have ha : m 0 ≤ m 1 :=
    le_trans (le_mul_of_one_le_left (hm 0).le (by norm_num)) h
  have q := (hm.one_le_ratio_iff A).mpr (ha.trans h')
  have g : m.gap B (m.theta A) ≤ m.gap A (m.theta A) := by
    rw [← hm.ratio_gap A]
    exact le_mul_of_one_le_left (hm.gap_theta_pos B).le q
  rw [hm.sin_theta, hm.sin_theta, mul_left_comm]
  exact mul_le_mul g (hm.mu_bound h h') (sqrt_nonneg _) (hm.gap_theta_pos A).le

private theorem angle_bound (h : 5 * m 0 ≤ m 1) (h' : m 1 ≤ m 2) :
    m.theta B ≤ (3 / 5) * m.theta A := by
  have a := hm.theta_mem A
  have ap : m.theta A ∈ Icc 0 π :=
    ⟨a.1.le, ((a.2.trans hm.alpha_lt).trans (half_lt_self pi_pos)).le⟩
  have u : 3 / 5 * m.theta A ∈ Icc 0 m.alpha :=
    ⟨mul_nonneg (by norm_num) a.1.le,
      le_trans (mul_le_of_le_one_left a.1.le (by norm_num)) a.2.le⟩
  have s := strictConcaveOn_sin_Icc.concaveOn.2 ap (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
  simp only [sin_zero, smul_eq_mul, mul_zero, add_zero] at s
  have mem {x : ℝ} (hx : x ∈ Icc 0 m.alpha) :=
    Ioo_subset_Icc_self (hm.angle_mem hx)
  exact (strictMonoOn_sin.le_iff_le
    (mem (Ioo_subset_Icc_self (hm.theta_mem B))) (mem u)).mp ((hm.sine_bound h h').trans s)

theorem big_angle (h : 5 * m 0 ≤ m 1) (h' : m 1 ≤ m 2) :
    π < 4 * m.theta A + m.theta B := by
  have eq : m.theta B = m.alpha - m.theta A := m.theta_other A
  linarith only [hm.alpha_bound h, hm.angle_bound h h', eq]

end Pos

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
