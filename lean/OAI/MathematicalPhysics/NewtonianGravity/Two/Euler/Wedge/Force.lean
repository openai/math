module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Real Set Wall Filter
open scoped Topology

variable (m : Wedge)

theorem K_zero (D : Wall) : m.K D 0 = m.K0 D := by simp [K]

theorem H_zero (D : Wall) :
    m.H D 0 = m.mass D * (m 1 + m.mass D.other) * √(m.muOut D) := by
  rw [H, zero_mul, add_zero, F, nearGap, farGap, mul_zero, mul_zero, sub_zero, add_zero,
    ← add_div, ← mul_add, div_inv_eq_mul]

namespace Pos
variable {m : Wedge} (hm : m.Pos) {s θ : ℝ}
include hm

/-! ## Slope range and gap conversion -/

theorem tan_alpha_pos : 0 < tan m.alpha := tan_pos_of_pos_of_lt_pi_div_two hm.alpha_pos hm.alpha_lt

theorem tan_strictMonoOn : StrictMonoOn tan (Icc 0 m.alpha) :=
  strictMonoOn_tan.mono (fun _ => hm.angle_mem)

theorem tan_mem_Ico (h : θ ∈ Ico 0 m.alpha) : tan θ ∈ Ico 0 (tan m.alpha) := by
  have hc := Ico_subset_Icc_self h
  exact ⟨tan_zero.symm.trans_le (hm.tan_strictMonoOn.monotoneOn
      ⟨le_rfl, hm.alpha_pos.le⟩ hc h.1),
    hm.tan_strictMonoOn hc ⟨hm.alpha_pos.le, le_rfl⟩ h.2⟩

theorem tan_mem (h : θ ∈ Ioo 0 m.alpha) : tan θ ∈ Ioo 0 (tan m.alpha) :=
  ⟨hm.tan_pos h, (hm.tan_mem_Ico ⟨h.1.le, h.2⟩).2⟩

theorem zero_mem_slope : (0 : ℝ) ∈ Ico 0 (tan m.alpha) :=
  ⟨le_rfl, hm.tan_alpha_pos⟩

theorem gap_eq_near (D : Wall) (h : θ ∈ Icc 0 m.alpha) :
    m.gap D.other θ = m.nearGap D (tan (m.ang D θ)) * cos (m.ang D θ) := by
  rw [hm.gap_other D, nearGap, sub_mul, mul_assoc,
    tan_mul_cos (hm.cos_pos (m.ang_mem_Icc D h)).ne', div_eq_mul_inv, mul_comm]

theorem span_eq_far (D : Wall) (h : θ ∈ Icc 0 m.alpha) :
    m.span θ = m.farGap D (tan (m.ang D θ)) * cos (m.ang D θ) := by
  rw [hm.span_jacobi D, farGap, add_mul, mul_assoc,
    tan_mul_cos (hm.cos_pos (m.ang_mem_Icc D h)).ne', div_eq_mul_inv, mul_comm]

theorem nearGap_wall (D : Wall) : m.nearGap D (tan m.alpha) = 0 := by
  have h : m.alpha ∈ Icc 0 m.alpha := ⟨hm.alpha_pos.le, le_rfl⟩
  have e := hm.gap_eq_near D (m.ang_mem_Icc D h)
  rw [gap, m.ang_other D, ang_ang, sub_self, sin_zero, zero_div] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (hm.cos_pos h).ne'

theorem nearGap_strictAnti (D : Wall) : StrictAnti (m.nearGap D) :=
  fun _ _ h => sub_lt_sub_left (mul_lt_mul_of_pos_left h (hm.nearCoef_pos D)) _

theorem farGap_strictMono (D : Wall) : StrictMono (m.farGap D) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (hm.farCoef_pos D)) _

theorem nearGap_pos (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) : 0 < m.nearGap D s :=
  (hm.nearGap_wall D).symm.trans_lt (hm.nearGap_strictAnti D h.2)

theorem farGap_pos (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) : 0 < m.farGap D s :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr (hm.sqrt_muOut_pos D))
    (mul_nonneg (hm.farCoef_pos D).le h.1)

theorem F_pos (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) : 0 < m.F D s :=
  add_pos (div_pos (mul_pos (hm.mass_pos D) (hm 1)) (hm.nearGap_pos D h))
    (div_pos (mul_pos (hm.mass_pos D) (hm.mass_pos _)) (hm.farGap_pos D h))

theorem V_eq_F (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ = m.K0 D / sin (m.ang D θ) +
      m.F D (tan (m.ang D θ)) / cos (m.ang D θ) := by
  have hc := Ioo_subset_Icc_self h
  rw [m.V_eq D, div_gap, hm.gap_eq_near D hc, hm.span_eq_far D hc, add_assoc,
    mul_comm (m 1), F, add_div, div_div, div_div]

/-! ## Differentiation -/

theorem analyticAt_nearCoef (D : Wall) :
    AnalyticAt ℝ (fun n : Wedge => n.nearCoef D) m := by
  have b := m.analyticAt_apply 1
  have c := m.analyticAt_mass D.other
  exact (c.div (b.add c) (hm.pair_pos _).ne').div
    (analytic_sqrt (hm.analyticAt_mu D) (hm.mu_pos D)) (hm.sqrt_mu_pos D).ne'

theorem analyticAt_farCoef (D : Wall) :
    AnalyticAt ℝ (fun n : Wedge => n.farCoef D) m := by
  have b := m.analyticAt_apply 1
  have c := m.analyticAt_mass D.other
  exact (b.div (b.add c) (hm.pair_pos _).ne').div
    (analytic_sqrt (hm.analyticAt_mu D) (hm.mu_pos D)) (hm.sqrt_mu_pos D).ne'

theorem analyticAt_F (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.F D p.2) (m, s) := by
  have base := lift_left s ((analytic_sqrt (hm.analyticAt_muOut D) (hm.muOut_pos D)).inv
    (hm.sqrt_muOut_pos D).ne')
  have n := base.sub ((lift_left s (hm.analyticAt_nearCoef D)).mul analyticAt_snd)
  have f := base.add ((lift_left s (hm.analyticAt_farCoef D)).mul analyticAt_snd)
  have a := lift_left s (m.analyticAt_mass D)
  have b := lift_left s (m.analyticAt_apply 1)
  have c := lift_left s (m.analyticAt_mass D.other)
  exact ((a.mul b).div n (hm.nearGap_pos D h).ne').add
    ((a.mul c).div f (hm.farGap_pos D h).ne')

theorem analyticAt_F' (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.F' D p.2) (m, s) :=
  partial_analytic (hm.analyticAt_F D h)

theorem hasDerivAt_F (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    HasDerivAt (m.F D) (m.F' D s) s :=
  (fix_left (hm.analyticAt_F D h)).differentiableAt.hasDerivAt

theorem analyticAt_H (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.H D p.2) (m, s) :=
  (hm.analyticAt_F D h).add (analyticAt_snd.mul (hm.analyticAt_F' D h))

theorem analyticAt_K (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.K D p.2) (m, s) :=
  (lift_left s (hm.analyticAt_K0 D)).sub
    ((analyticAt_snd.pow 2).mul (hm.analyticAt_F' D h))

theorem F'_eq (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) :
    m.F' D s = m.mass D * √(m.mu D) *
      (1 / m.nearGap D s ^ 2 - 1 / m.farGap D s ^ 2) := by
  have lin (a : ℝ) : HasDerivAt (fun x => a * x) a s := by
    simpa only [mul_one] using! (hasDerivAt_id s).const_mul a
  have n : HasDerivAt (m.nearGap D) (-m.nearCoef D) s := (lin _).const_sub _
  have f : HasDerivAt (m.farGap D) (m.farCoef D) s := (lin _).const_add _
  have a := (hasDerivAt_const s (m.mass D * m 1)).div n (hm.nearGap_pos D h).ne'
  have b := (hasDerivAt_const s (m.mass D * m.mass D.other)).div f (hm.farGap_pos D h).ne'
  apply (hm.hasDerivAt_F D h).unique
  refine (a.add b).congr_deriv ?_
  rw [zero_mul, mul_neg, zero_sub, neg_neg, mul_assoc, mul_comm (m 1), hm.nearCoef_mul,
    zero_mul, zero_sub, mul_assoc, mul_comm (m.mass D.other), hm.farCoef_mul]
  ring

theorem F'_zero (D : Wall) : m.F' D 0 = 0 := by
  rw [hm.F'_eq D hm.zero_mem_slope, nearGap, farGap, mul_zero, mul_zero,
    add_zero, sub_zero, sub_self, mul_zero]

/-! ## Monotonicity -/

theorem strictMonoOn_F' (D : Wall) : StrictMonoOn (m.F' D) (Ico 0 (tan m.alpha)) := by
  intro x hx y hy lt
  have smaller {p q : ℝ} (hp : 0 < p) (pq : p < q) : 1 / q ^ 2 < 1 / p ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos hp _) (pow_lt_pow_left₀ pq hp.le (by decide))
  rw [hm.F'_eq D hx, hm.F'_eq D hy]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (hm.mass_pos D) (hm.sqrt_mu_pos D))
  exact sub_lt_sub (smaller (hm.nearGap_pos D hy) (hm.nearGap_strictAnti D lt))
    (smaller (hm.farGap_pos D hx) (hm.farGap_strictMono D lt))

theorem F'_nonneg (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) : 0 ≤ m.F' D s :=
  (hm.F'_zero D).symm.trans_le
    ((hm.strictMonoOn_F' D).monotoneOn hm.zero_mem_slope h h.1)

theorem F'_pos (D : Wall) (h : s ∈ Ioo 0 (tan m.alpha)) : 0 < m.F' D s :=
  (hm.F'_zero D).symm.trans_lt (hm.strictMonoOn_F' D hm.zero_mem_slope
    (Ioo_subset_Ico_self h) h.1)

theorem strictMonoOn_F (D : Wall) : StrictMonoOn (m.F D) (Ico 0 (tan m.alpha)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ h => (hm.hasDerivAt_F D h).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  exact fun _ h => hm.F'_pos D h

theorem H_pos (D : Wall) (h : s ∈ Ico 0 (tan m.alpha)) : 0 < m.H D s :=
  add_pos_of_pos_of_nonneg (hm.F_pos D h) (mul_nonneg h.1 (hm.F'_nonneg D h))

theorem strictMonoOn_H (D : Wall) : StrictMonoOn (m.H D) (Ico 0 (tan m.alpha)) :=
  fun _ hx _ hy lt => add_lt_add (hm.strictMonoOn_F D hx hy lt)
    (mul_lt_mul'' lt (hm.strictMonoOn_F' D hx hy lt) hx.1 (hm.F'_nonneg D hx))

theorem strictAntiOn_K (D : Wall) : StrictAntiOn (m.K D) (Ico 0 (tan m.alpha)) :=
  fun _ hx _ hy lt => sub_lt_sub_left
    (mul_lt_mul'' (pow_lt_pow_left₀ lt hx.1 (by decide))
      (hm.strictMonoOn_F' D hx hy lt) (sq_nonneg _) (hm.F'_nonneg D hx)) _

/-! ## Force identities -/

theorem radial_force (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ =
      m.H D (tan (m.ang D θ)) / cos (m.ang D θ) +
      m.K D (tan (m.ang D θ)) / sin (m.ang D θ) := by
  rw [hm.V_eq_F D h, H, K]
  have hs := hm.sin_pos (m.ang_mem_Ioo D h)
  have hc := hm.cos_pos (Ioo_subset_Icc_self (m.ang_mem_Ioo D h))
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

private theorem K_div (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.K D (tan (m.ang D θ)) / sin (m.ang D θ) ^ 2 =
      m.K0 D / sin (m.ang D θ) ^ 2 -
      m.mass D * √(m.mu D) *
        (1 / m.gap D.other θ ^ 2 - 1 / m.span θ ^ 2) := by
  have hc := Ioo_subset_Icc_self h
  have ha := m.ang_mem_Ioo D h
  rw [K, sub_div, hm.F'_eq D (Ioo_subset_Ico_self (hm.tan_mem ha)),
    hm.gap_eq_near D hc, hm.span_eq_far D hc, mul_pow, mul_pow, ← div_div, ← div_div]
  refine congrArg₂ (· - ·) rfl ?_
  rw [← sub_div _ _ (cos _ ^ 2), ← mul_div_assoc _ _ (cos _ ^ 2), tan_eq_sin_div_cos,
    div_pow, div_mul_eq_mul_div, div_right_comm,
    mul_div_cancel_left₀ _ (pow_pos (hm.sin_pos ha) _).ne']

private theorem gapK0 (D : Wall) (θ : ℝ) :
    (m 1 + m.mass D.other) / m.gap D θ ^ 2 * √(m.mu D) =
      m.K0 D / sin (m.ang D θ) ^ 2 := by
  rw [gap, div_pow, sq_sqrt (hm.mu_pos D).le, div_div_eq_mul_div,
    div_mul_eq_mul_div, K0, mu, mul_div_cancel₀ _ (hm.pair_pos _).ne']

theorem K_force (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ * sin (m.ang D θ) - D.sgn * m.V' θ * cos (m.ang D θ) =
      m.K D (tan (m.ang D θ)) / sin (m.ang D θ) ^ 2 := by
  have nz := (hm.sqrt_mu_pos D).ne'
  calc
    _ = (m.V θ * m.gap D θ - m.V' θ * m.gap' D θ) * √(m.mu D) := by
      rw [sub_mul, mul_assoc (m.V θ), mul_assoc (m.V' θ), gap, gap',
        div_mul_cancel₀ _ nz, div_mul_cancel₀ _ nz]
      ac_rfl
    _ = _ := by
      rw [hm.gap_force D h, sub_mul, hm.gapK0, hm.K_div D h,
        mul_right_comm (m.mass D)]

omit hm in
private theorem other_force {C S V w H K : ℝ} (c : C ≠ 0) (s : S ≠ 0)
    (unit : S ^ 2 + C ^ 2 = 1) (rad : V = H / C + K / S)
    (y : V * S - w * C = K / S ^ 2) :
    V * C + w * S = H / C ^ 2 := by
  rw [sq, ← div_div, eq_div_iff c]
  rw [sq, ← div_div, eq_div_iff s] at y
  linear_combination rad - y + V * unit

theorem H_force (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ * cos (m.ang D θ) + D.sgn * m.V' θ * sin (m.ang D θ) =
      m.H D (tan (m.ang D θ)) / cos (m.ang D θ) ^ 2 :=
  other_force (hm.cos_pos (m.ang_mem_Icc D (Ioo_subset_Icc_self h))).ne'
    (hm.sin_pos (m.ang_mem_Ioo D h)).ne' (sin_sq_add_cos_sq _)
    (hm.radial_force D h) (hm.K_force D h)

theorem H_euler (D : Wall) :
    m.H D (tan (m.theta D)) = m.star * cos (m.theta D) ^ 3 := by
  have h := hm.H_force D (hm.theta_mem A)
  rw [hm.V'_theta, mul_zero, zero_mul, add_zero, ang_theta,
    eq_div_iff (pow_pos (hm.cos_theta_pos D) _).ne'] at h
  rw [← h, star, mul_assoc, ← pow_succ']

theorem K_euler (D : Wall) :
    m.K D (tan (m.theta D)) = m.star * sin (m.theta D) ^ 3 := by
  have h := hm.K_force D (hm.theta_mem A)
  rw [hm.V'_theta, mul_zero, zero_mul, sub_zero, ang_theta,
    eq_div_iff (pow_pos (hm.sin_theta_pos D) _).ne'] at h
  rw [← h, star, mul_assoc, ← pow_succ']

theorem K_euler_pos (D : Wall) : 0 < m.K D (tan (m.theta D)) := by
  rw [hm.K_euler]
  exact mul_pos hm.star_pos (pow_pos (hm.sin_theta_pos D) _)

theorem K_pos (D : Wall) (h : s ∈ Icc 0 (tan (m.theta D))) : 0 < m.K D s := by
  have hθ := Ioo_subset_Ico_self (hm.tan_mem (hm.theta_mem D))
  exact (hm.K_euler_pos D).trans_le
    ((hm.strictAntiOn_K D).antitoneOn ⟨h.1, h.2.trans_lt hθ.2⟩ hθ h.2)

end Pos

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
