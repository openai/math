module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Real Set Wall Filter
open scoped Topology

section Regularity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem lift_left {f : E → F} {x : E} (y : G) (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun p : E × G => f p.1) (x, y) :=
  h.comp_of_eq analyticAt_fst rfl

theorem fix_left {f : E × F → G} {x : E} {y : F} (h : AnalyticAt ℝ f (x, y)) :
    AnalyticAt ℝ (fun z => f (x, z)) y :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem analytic_sqrt {f : E → ℝ} {x : E} (h : AnalyticAt ℝ f x) (hp : 0 < f x) :
    AnalyticAt ℝ (fun y => √(f y)) x :=
  (contDiffAt_sqrt hp.ne').analyticAt.comp h

end Regularity

theorem isOpen_pos : IsOpen {m : Wedge | m.Pos} := by
  simp only [Pos, ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

theorem Pos.eventually {m : Wedge} (hm : m.Pos) : ∀ᶠ m' in 𝓝 m, m'.Pos :=
  isOpen_pos.mem_nhds hm

variable (m : Wedge)

theorem analyticAt_apply (i : Fin 3) : AnalyticAt ℝ (fun n : Wedge => n i) m :=
  (ContinuousLinearMap.proj i : Wedge →L[ℝ] ℝ).analyticAt _

theorem analyticAt_mass (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.mass D) m :=
  m.analyticAt_apply D.idx

theorem analyticAt_total : AnalyticAt ℝ total m :=
  ((m.analyticAt_apply 0).add (m.analyticAt_apply 1)).add (m.analyticAt_apply 2)

theorem total_eq (D : Wall) : m.total = m.mass D + m 1 + m.mass D.other := by
  cases D
  · rfl
  · change m 0 + m 1 + m 2 = m 2 + m 1 + m 0
    ac_rfl

theorem span_eq (D : Wall) (θ : ℝ) : m.span θ = m.gap D θ + m.gap D.other θ := by
  cases D
  · rfl
  · exact add_comm ..

theorem V_eq (D : Wall) (θ : ℝ) :
    m.V θ = m 1 * m.mass D.other / m.gap D θ + m 1 * m.mass D / m.gap D.other θ +
      m.mass D * m.mass D.other / m.span θ := by
  cases D
  · rfl
  · unfold V
    rw [add_comm (_ / m.gap A θ), mul_comm (m 0)]
    rfl

theorem div_gap (D : Wall) (θ : ℝ) :
    m 1 * m.mass D.other / m.gap D θ = m.K0 D / sin (m.ang D θ) :=
  div_div_eq_mul_div ..

theorem reg_eq (D : Wall) (θ : ℝ) :
    m.reg θ = sin (m.ang D θ) * sin (m.ang D.other θ) := by
  cases D
  · rfl
  · exact mul_comm ..

theorem reg_wall (D : Wall) : m.reg (m.ang D 0) = 0 := by
  rw [m.reg_eq D, ang_ang, sin_zero, zero_mul]

theorem regV_wall (D : Wall) : m.regV (m.ang D 0) = m.K0 D * sin m.alpha := by
  rw [regV, reg_wall, zero_mul, add_zero]
  cases D <;> simp

theorem hasDerivAt_ang (D : Wall) (θ : ℝ) :
    HasDerivAt (m.ang D) D.sgn θ := by
  cases D
  · exact hasDerivAt_id θ
  · exact (hasDerivAt_id θ).const_sub m.alpha

theorem deriv_reg_wall (D : Wall) :
    deriv m.reg (m.ang D 0) = D.sgn * sin m.alpha := by
  let θ := m.ang D 0
  have h := ((m.hasDerivAt_ang D θ).sin.mul
    (m.hasDerivAt_ang D.other θ).sin).deriv
  rw [show m.reg = (fun t => sin (m.ang D t) * sin (m.ang D.other t)) from
    funext (m.reg_eq D)]
  refine h.trans ?_
  simp only [ang_other, θ, ang_ang, cos_zero, sin_zero, zero_mul, add_zero, sub_zero, one_mul]

namespace Pos
variable {m : Wedge} (hm : m.Pos)
include hm

theorem mass_pos (D : Wall) : 0 < m.mass D := hm D.idx
theorem total_pos : 0 < m.total := add_pos (add_pos (hm 0) (hm 1)) (hm 2)

theorem pair_pos (D : Wall) : 0 < m 1 + m.mass D := add_pos (hm 1) (hm.mass_pos D)

theorem mu_pos (D : Wall) : 0 < m.mu D :=
  div_pos (mul_pos (hm 1) (hm.mass_pos _)) (hm.pair_pos _)

theorem muOut_pos (D : Wall) : 0 < m.muOut D :=
  div_pos (mul_pos (hm.mass_pos _) (hm.pair_pos _)) hm.total_pos

theorem sqrt_mu_pos (D : Wall) : 0 < √(m.mu D) := sqrt_pos.2 (hm.mu_pos D)
theorem sqrt_muOut_pos (D : Wall) : 0 < √(m.muOut D) := sqrt_pos.2 (hm.muOut_pos D)

theorem K0_pos (D : Wall) : 0 < m.K0 D :=
  mul_pos (mul_pos (hm 1) (hm.mass_pos _)) (hm.sqrt_mu_pos D)

theorem analyticAt_mu (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.mu D) m := by
  have a := m.analyticAt_apply 1
  have b := m.analyticAt_mass D.other
  exact (a.mul b).div (a.add b) (hm.pair_pos _).ne'

theorem analyticAt_muOut (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.muOut D) m :=
  ((m.analyticAt_mass D).mul ((m.analyticAt_apply 1).add
    (m.analyticAt_mass D.other))).div m.analyticAt_total hm.total_pos.ne'

theorem analyticAt_K0 (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.K0 D) m :=
  ((m.analyticAt_apply 1).mul (m.analyticAt_mass D.other)).mul
    (analytic_sqrt (hm.analyticAt_mu D) (hm.mu_pos D))

/-! ## The opening -/

local notation "den" => (m 0 + m 1) * (m 1 + m 2)
local notation "arg" => √(m 0 * m 2 / den)

private theorem den_pos : 0 < den :=
  mul_pos (add_pos (hm 0) (hm 1)) (add_pos (hm 1) (hm 2))

private theorem quot_pos : 0 < m 0 * m 2 / den :=
  div_pos (mul_pos (hm 0) (hm 2)) hm.den_pos

private theorem arg_pos : 0 < arg := sqrt_pos.2 hm.quot_pos
private theorem low : -1 < arg := (neg_neg_of_pos zero_lt_one).trans hm.arg_pos

private theorem high : arg < 1 := by
  have h : m 0 * m 2 / den < 1 :=
    (div_lt_one hm.den_pos).mpr <| mul_lt_mul'' (lt_add_of_pos_right _ (hm 1))
      (lt_add_of_pos_left _ (hm 1)) (hm 0).le (hm 2).le
  exact (sqrt_lt_sqrt hm.quot_pos.le h).trans_eq sqrt_one

theorem alpha_pos : 0 < m.alpha := arccos_pos.mpr hm.high

theorem alpha_lt : m.alpha < π / 2 := arccos_lt_pi_div_two.mpr hm.arg_pos

theorem cos_alpha : cos m.alpha = arg := cos_arccos hm.low.le hm.high.le

theorem sin_alpha : sin m.alpha = √(m 1 * m.total / den) := by
  rw [alpha, sin_arccos, sq_sqrt hm.quot_pos.le, one_sub_div hm.den_pos.ne']
  rw [show den - m 0 * m 2 = m 1 * m.total from by unfold total; ring]

theorem analyticAt_alpha : AnalyticAt ℝ alpha m := by
  have a := m.analyticAt_apply 0
  have b := m.analyticAt_apply 1
  have c := m.analyticAt_apply 2
  have q := (a.mul c).div ((a.add b).mul (b.add c)) hm.den_pos.ne'
  exact (contDiffAt_arccos hm.low.ne' hm.high.ne).analyticAt.comp_of_eq
    (analytic_sqrt q hm.quot_pos) rfl

omit hm in
private theorem den_eq (D : Wall) :
    den = (m 1 + m.mass D) * (m 1 + m.mass D.other) := by
  rw [add_comm (m 0)]
  cases D
  · rfl
  · exact mul_comm ..

theorem cos_alpha_mu (D : Wall) :
    cos m.alpha = √(m.mu D) * √(m.mu D.other) / m 1 := by
  have hp : m 0 * m 2 = m.mass D * m.mass D.other := by
    cases D
    · rfl
    · exact mul_comm ..
  rw [eq_div_iff (hm 1).ne', ← sqrt_mul (hm.mu_pos D).le, hm.cos_alpha]
  calc
    arg * m 1 = √(m 0 * m 2 / den * (m 1) ^ 2) := by
      rw [sqrt_mul hm.quot_pos.le, sqrt_sq (hm 1).le]
    _ = _ := congrArg sqrt (by
      rw [hp, den_eq D, mu, mu, other_other]
      simp only [div_eq_mul_inv, mul_inv, pow_two]
      ac_rfl)

theorem sin_alpha_mu (D : Wall) :
    sin m.alpha = √(m.mu D.other) / √(m.muOut D) := by
  rw [hm.sin_alpha, ← sqrt_div (hm.mu_pos D.other).le]
  apply congrArg sqrt
  rw [den_eq D, mu, other_other, muOut]
  rw [div_div_div_eq, mul_comm (m 1) (m.mass D), mul_assoc (m.mass D),
    mul_left_comm _ (m.mass D), mul_div_mul_left _ _ (hm.mass_pos D).ne']

/-! ## The unit arc -/

variable {θ : ℝ}

theorem angle_mem (h : θ ∈ Icc 0 m.alpha) : θ ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨(neg_neg_of_pos pi_div_two_pos).trans_le h.1, h.2.trans_lt hm.alpha_lt⟩

theorem cos_pos (h : θ ∈ Icc 0 m.alpha) : 0 < cos θ :=
  cos_pos_of_mem_Ioo (hm.angle_mem h)

theorem sin_pos' (h : θ ∈ Ioc 0 m.alpha) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h.1 (h.2.trans_lt <| hm.alpha_lt.trans <| half_lt_self pi_pos)

theorem sin_pos (h : θ ∈ Ioo 0 m.alpha) : 0 < sin θ :=
  hm.sin_pos' ⟨h.1, h.2.le⟩

theorem sin_nonneg (h : θ ∈ Icc 0 m.alpha) : 0 ≤ sin θ :=
  sin_nonneg_of_nonneg_of_le_pi h.1
    (h.2.trans (hm.alpha_lt.trans (half_lt_self pi_pos)).le)

theorem tan_pos (h : θ ∈ Ioo 0 m.alpha) : 0 < tan θ :=
  tan_pos_of_pos_of_lt_pi_div_two h.1 (h.2.trans hm.alpha_lt)

theorem sin_alpha_pos : 0 < sin m.alpha := hm.sin_pos' ⟨hm.alpha_pos, le_rfl⟩

theorem reg_nonneg (h : θ ∈ Icc 0 m.alpha) : 0 ≤ m.reg θ :=
  mul_nonneg (hm.sin_nonneg h) (hm.sin_nonneg (m.ang_mem_Icc B h))

theorem reg_pos (h : θ ∈ Ioo 0 m.alpha) : 0 < m.reg θ :=
  mul_pos (hm.sin_pos h) (hm.sin_pos (m.ang_mem_Ioo B h))

theorem gap_nonneg (D : Wall) (h : θ ∈ Icc 0 m.alpha) : 0 ≤ m.gap D θ :=
  div_nonneg (hm.sin_nonneg (m.ang_mem_Icc D h)) (sqrt_nonneg _)

theorem gap_pos (D : Wall) (h : θ ∈ Ioo 0 m.alpha) : 0 < m.gap D θ :=
  div_pos (hm.sin_pos (m.ang_mem_Ioo D h)) (hm.sqrt_mu_pos _)

theorem span_pos (h : θ ∈ Icc 0 m.alpha) : 0 < m.span θ := by
  rcases h.1.eq_or_lt with rfl | h₁
  · refine add_pos_of_nonneg_of_pos (hm.gap_nonneg A h) (div_pos ?_ (hm.sqrt_mu_pos _))
    rw [ang_B, sub_zero]
    exact hm.sin_alpha_pos
  · exact add_pos_of_pos_of_nonneg
      (div_pos (hm.sin_pos' ⟨h₁, h.2⟩) (hm.sqrt_mu_pos _)) (hm.gap_nonneg B h)

theorem V_pos (h : θ ∈ Ioo 0 m.alpha) : 0 < m.V θ :=
  add_pos (add_pos (div_pos (mul_pos (hm 1) (hm 2)) (hm.gap_pos _ h))
    (div_pos (mul_pos (hm 1) (hm 0)) (hm.gap_pos _ h)))
    (div_pos (mul_pos (hm 0) (hm 2)) (hm.span_pos (Ioo_subset_Icc_self h)))

private theorem reg_term (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.reg θ * (m 1 * m.mass D.other / m.gap D θ) = m.K0 D * sin (m.ang D.other θ) := by
  rw [div_gap, m.reg_eq D, mul_right_comm, mul_div_cancel₀]
  exact (hm.sin_pos (m.ang_mem_Ioo D h)).ne'

theorem regV_eq (h : θ ∈ Ioo 0 m.alpha) : m.regV θ = m.reg θ * m.V θ := by
  rw [V, mul_add, mul_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (hm.reg_term A h).symm (hm.reg_term B h).symm) rfl

theorem regV_pos (h : θ ∈ Icc 0 m.alpha) : 0 < m.regV θ := by
  have wall (D : Wall) : 0 < m.regV (m.ang D 0) := by
    rw [regV_wall]
    exact mul_pos (hm.K0_pos D) hm.sin_alpha_pos
  rcases h.1.eq_or_lt with rfl | hlo
  · exact wall A
  rcases h.2.eq_or_lt with rfl | hhi
  · simpa only [ang_B, sub_zero] using wall B
  have hi : θ ∈ Ioo 0 m.alpha := ⟨hlo, hhi⟩
  rw [hm.regV_eq hi]
  exact mul_pos (hm.reg_pos hi) (hm.V_pos hi)

theorem analyticAt_ang (D : Wall) (θ : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.ang D p.2) (m, θ) := by
  cases D
  · exact analyticAt_snd
  · exact (lift_left θ hm.analyticAt_alpha).sub analyticAt_snd

theorem analyticAt_sin_ang (D : Wall) (θ : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => sin (p.1.ang D p.2)) (m, θ) :=
  analyticAt_sin.fun_comp (hm.analyticAt_ang D θ)

theorem analyticAt_reg (θ : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.reg p.2) (m, θ) :=
  (hm.analyticAt_sin_ang A θ).mul (hm.analyticAt_sin_ang B θ)

theorem analyticAt_gap (D : Wall) (θ : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.gap D p.2) (m, θ) :=
  (hm.analyticAt_sin_ang D θ).div
    (lift_left θ (analytic_sqrt (hm.analyticAt_mu D) (hm.mu_pos D)))
    (hm.sqrt_mu_pos D).ne'

theorem analyticAt_span (θ : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.span p.2) (m, θ) :=
  (hm.analyticAt_gap A θ).add (hm.analyticAt_gap B θ)

private theorem analyticAt_span_term (h : θ ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1 0 * p.1 2 / p.1.span p.2) (m, θ) :=
  (lift_left θ ((m.analyticAt_apply 0).mul (m.analyticAt_apply 2))).div
    (hm.analyticAt_span θ) (hm.span_pos h).ne'

theorem analyticAt_regV (h : θ ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.regV p.2) (m, θ) := by
  have bin (D : Wall) :=
    (lift_left θ (hm.analyticAt_K0 D)).mul (hm.analyticAt_sin_ang D.other θ)
  exact ((bin A).add (bin B)).add ((hm.analyticAt_reg θ).mul (hm.analyticAt_span_term h))

theorem analyticAt_V (h : θ ∈ Ioo 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.V p.2) (m, θ) := by
  have bin (D : Wall) :=
    (lift_left θ ((m.analyticAt_apply 1).mul (m.analyticAt_mass D.other))).div
      (hm.analyticAt_gap D θ) (hm.gap_pos D h).ne'
  exact ((bin A).add (bin B)).add (hm.analyticAt_span_term (Ioo_subset_Icc_self h))

/-! ## Jacobi gaps -/

theorem nearCoef_pos (D : Wall) : 0 < m.nearCoef D :=
  div_pos (div_pos (hm.mass_pos _) (hm.pair_pos _)) (hm.sqrt_mu_pos _)

theorem farCoef_pos (D : Wall) : 0 < m.farCoef D :=
  div_pos (div_pos (hm 1) (hm.pair_pos _)) (hm.sqrt_mu_pos _)

theorem nearCoef_mul (D : Wall) : m.nearCoef D * m 1 = √(m.mu D) := by
  rw [nearCoef, div_mul_eq_mul_div, div_eq_iff (hm.sqrt_mu_pos D).ne',
    mul_self_sqrt (hm.mu_pos D).le, div_mul_eq_mul_div, mul_comm _ (m 1)]
  rfl

theorem farCoef_mul (D : Wall) : m.farCoef D * m.mass D.other = √(m.mu D) := by
  rw [farCoef, div_mul_eq_mul_div, div_eq_iff (hm.sqrt_mu_pos D).ne',
    mul_self_sqrt (hm.mu_pos D).le, div_mul_eq_mul_div]
  rfl

theorem coef_add (D : Wall) : m.nearCoef D + m.farCoef D = (√(m.mu D))⁻¹ := by
  rw [add_comm, nearCoef, farCoef, ← add_div, ← add_div, div_self (hm.pair_pos _).ne', one_div]

theorem gap_other (D : Wall) (θ : ℝ) :
    m.gap D.other θ =
      cos (m.ang D θ) / √(m.muOut D) - m.nearCoef D * sin (m.ang D θ) := by
  have hc : cos m.alpha = m.nearCoef D * √(m.mu D.other) := by
    rw [hm.cos_alpha_mu D, ← div_mul_eq_mul_div, ← hm.nearCoef_mul D,
      mul_div_cancel_right₀ _ (hm 1).ne']
  rw [gap, ang_other, sin_sub, hm.sin_alpha_mu D, hc,
    div_eq_iff (hm.sqrt_mu_pos _).ne']
  ring

theorem span_jacobi (D : Wall) (θ : ℝ) :
    m.span θ = cos (m.ang D θ) / √(m.muOut D) + m.farCoef D * sin (m.ang D θ) := by
  rw [m.span_eq D, hm.gap_other D, gap, div_eq_mul_inv, ← hm.coef_add D]
  ring

theorem cos_div (D : Wall) (θ : ℝ) :
    cos (m.ang D θ) / √(m.muOut D) =
      m.gap D.other θ + m.mass D.other / (m 1 + m.mass D.other) * m.gap D θ := by
  rw [hm.gap_other D, gap, nearCoef]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, sub_add_cancel]

end Pos

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
