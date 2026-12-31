module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Real Set Wall Filter
open scoped Topology

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {x : E} {y : ℝ}

private theorem partial_eq (hf : AnalyticAt ℝ f (x, y)) :
    deriv (fun z => f (x, z)) y = fderiv ℝ f (x, y) (0, 1) := by
  have line := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (HasFDerivAt.comp_hasDerivAt y hf.differentiableAt.hasFDerivAt line).deriv

theorem partial_analytic (hf : AnalyticAt ℝ f (x, y)) :
    AnalyticAt ℝ (fun p : E × ℝ => deriv (fun z => f (p.1, z)) p.2) (x, y) := by
  have ha := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)).analyticAt
  refine ((ha _).comp hf.fderiv).congr ?_
  exact hf.eventually_analyticAt.mono fun _ h => (partial_eq h).symm

private theorem invertible {g : ℝ →L[ℝ] ℝ} (h : g 1 ≠ 0) : g.IsInvertible := by
  refine ⟨Units.mk0 _ h • ContinuousLinearEquiv.refl ℝ ℝ,
    ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one _

private theorem implicit_analytic [CompleteSpace E] (hf : AnalyticAt ℝ f (x, y))
    (hd : deriv (fun z => f (x, z)) y ≠ 0) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ g x = y ∧ ∀ᶠ z in 𝓝 x, f (z, g z) = f (x, y) := by
  rw [partial_eq hf] at hd
  have hi : (fderiv ℝ f (x, y) ∘L .inr ℝ E ℝ).IsInvertible := invertible hd
  have c := hf.contDiffAt (n := ⊤)
  exact ⟨_, (c.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    c.implicitFunction_apply_self _ hi, c.eventually_apply_implicitFunction _ hi⟩

end Calculus

/-! ## Derivatives of the potential

If g is a sinusoid, then a/g has second derivative
`a * (g² + 2g'²) / g³`, positive wherever g is positive (for positive a).
-/

noncomputable def recp' (a g g' : ℝ) := -(a * g') / g ^ 2

noncomputable def recp'' (a g g' : ℝ) := a * (g ^ 2 + 2 * g' ^ 2) / g ^ 3

private theorem recp''_pos {a g g' : ℝ} (ha : 0 < a) (hg : 0 < g) :
    0 < recp'' a g g' :=
  div_pos (mul_pos ha (add_pos_of_pos_of_nonneg (pow_pos hg _)
    (mul_nonneg (by norm_num) (sq_nonneg _)))) (pow_pos hg _)

private theorem hasDerivAt_recp (a : ℝ) {g : ℝ → ℝ} {x g' : ℝ}
    (hg : HasDerivAt g g' x) (hp : 0 < g x) :
    HasDerivAt (fun t => a / g t) (recp' a (g x) g') x := by
  simpa only [zero_mul, zero_sub] using! (hasDerivAt_const x a).div hg hp.ne'

private theorem hasDerivAt_recp' (a : ℝ) {g g' : ℝ → ℝ} {x : ℝ}
    (hg : HasDerivAt g (g' x) x) (hg' : HasDerivAt g' (-g x) x) (hp : 0 < g x) :
    HasDerivAt (fun t => recp' a (g t) (g' t)) (recp'' a (g x) (g' x)) x := by
  refine ((hg'.const_mul a).neg.div (hg.pow 2) (pow_pos hp 2).ne').congr_deriv ?_
  simp only [recp'', Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

variable (m : Wedge)

noncomputable def gap' (D : Wall) (θ : ℝ) :=
  cos (m.ang D θ) * D.sgn / √(m.mu D)

noncomputable def span' (θ : ℝ) := m.gap' A θ + m.gap' B θ

theorem span'_eq (D : Wall) (θ : ℝ) : m.span' θ = m.gap' D θ + m.gap' D.other θ := by
  cases D
  · rfl
  · exact add_comm ..

theorem hasDerivAt_gap (D : Wall) (θ : ℝ) : HasDerivAt (m.gap D) (m.gap' D θ) θ :=
  (m.hasDerivAt_ang D θ).sin.div_const _

theorem hasDerivAt_gap' (D : Wall) (θ : ℝ) :
    HasDerivAt (m.gap' D) (-m.gap D θ) θ := by
  refine (((m.hasDerivAt_ang D θ).cos.mul_const D.sgn).div_const _).congr_deriv ?_
  rw [mul_assoc, ← sq, sgn_sq, mul_one, neg_div]
  rfl

theorem hasDerivAt_span (θ : ℝ) : HasDerivAt m.span (m.span' θ) θ :=
  (m.hasDerivAt_gap A θ).add (m.hasDerivAt_gap B θ)

theorem hasDerivAt_span' (θ : ℝ) : HasDerivAt m.span' (-m.span θ) θ := by
  rw [span, neg_add]
  exact (m.hasDerivAt_gap' A θ).add (m.hasDerivAt_gap' B θ)

namespace Pos
variable {m : Wedge} (hm : m.Pos) {θ : ℝ}
include hm

theorem hasDerivAt_V (h : θ ∈ Ioo 0 m.alpha) : HasDerivAt m.V (m.V' θ) θ :=
  (fix_left (hm.analyticAt_V h)).differentiableAt.hasDerivAt

theorem analyticAt_V' (h : θ ∈ Ioo 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.V' p.2) (m, θ) :=
  partial_analytic (hm.analyticAt_V h)

theorem hasDerivAt_V' (h : θ ∈ Ioo 0 m.alpha) : HasDerivAt m.V' (m.V'' θ) θ :=
  (fix_left (hm.analyticAt_V' h)).differentiableAt.hasDerivAt

theorem analyticAt_V'' (h : θ ∈ Ioo 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × ℝ => p.1.V'' p.2) (m, θ) :=
  partial_analytic (hm.analyticAt_V' h)

theorem V'_eq (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V' θ =
      recp' (m 1 * m.mass D.other) (m.gap D θ) (m.gap' D θ) +
      recp' (m 1 * m.mass D) (m.gap D.other θ) (m.gap' D.other θ) +
      recp' (m.mass D * m.mass D.other) (m.span θ) (m.span' θ) := by
  apply (hm.hasDerivAt_V h).unique
  rw [funext (m.V_eq D)]
  have bin (W : Wall) (a : ℝ) :=
    hasDerivAt_recp a (m.hasDerivAt_gap W _) (hm.gap_pos W h)
  exact ((bin D _).add (bin D.other _)).add
    (hasDerivAt_recp _ (m.hasDerivAt_span _) (hm.span_pos (Ioo_subset_Icc_self h)))

theorem V''_eq (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V'' θ =
      recp'' (m 1 * m.mass D.other) (m.gap D θ) (m.gap' D θ) +
      recp'' (m 1 * m.mass D) (m.gap D.other θ) (m.gap' D.other θ) +
      recp'' (m.mass D * m.mass D.other) (m.span θ) (m.span' θ) := by
  apply (hm.hasDerivAt_V' h).unique
  have bin (W : Wall) (a : ℝ) :=
    hasDerivAt_recp' a (m.hasDerivAt_gap W _) (m.hasDerivAt_gap' W _) (hm.gap_pos W h)
  have far := hasDerivAt_recp' (m.mass D * m.mass D.other) (m.hasDerivAt_span _)
    (m.hasDerivAt_span' _) (hm.span_pos (Ioo_subset_Icc_self h))
  refine (((bin D _).add (bin D.other _)).add far).congr_of_eventuallyEq ?_
  exact mem_of_superset (isOpen_Ioo.mem_nhds h) (fun _ h' => hm.V'_eq D h')

theorem V''_pos (h : θ ∈ Ioo 0 m.alpha) : 0 < m.V'' θ := by
  rw [hm.V''_eq A h]
  exact add_pos (add_pos
    (recp''_pos (mul_pos (hm 1) (hm.mass_pos _)) (hm.gap_pos _ h))
    (recp''_pos (mul_pos (hm 1) (hm.mass_pos _)) (hm.gap_pos _ h)))
    (recp''_pos (mul_pos (hm.mass_pos _) (hm.mass_pos _))
      (hm.span_pos (Ioo_subset_Icc_self h)))

theorem strictMonoOn_V' : StrictMonoOn m.V' (Ioo 0 m.alpha) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ h => (hm.hasDerivAt_V' h).continuousAt.continuousWithinAt)
    (fun _ h => hm.V''_pos (interior_subset h))

/-! ## Unique minimum

For existence, maximize 1/V = reg/regV, continuous on the closed arc
and vanishing at the endpoints.
-/

private theorem exists_min : ∃ θ ∈ Ioo 0 m.alpha, IsMinOn m.V (Ioo 0 m.alpha) θ := by
  let f := m.reg / m.regV
  have eq {x} (hx : x ∈ Ioo 0 m.alpha) : f x = (m.V x)⁻¹ := by
    change m.reg x / m.regV x = _
    rw [hm.regV_eq hx, ← div_div, div_self (hm.reg_pos hx).ne', one_div]
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hm.alpha_pos
  have cont : ContinuousOn f (Icc 0 m.alpha) := fun x h =>
    ((fix_left (hm.analyticAt_reg x)).div (fix_left (hm.analyticAt_regV h))
      (hm.regV_pos h).ne').continuousAt.continuousWithinAt
  obtain ⟨x, hc, max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨y, Ioo_subset_Icc_self hy⟩ cont
  have hp : 0 < f x :=
    lt_of_lt_of_le (by rw [eq hy]; exact inv_pos.mpr (hm.V_pos hy))
      (max (Ioo_subset_Icc_self hy))
  have wall (D : Wall) : x ≠ m.ang D 0 := by
    intro h
    apply hp.ne'
    change m.reg x / m.regV x = _
    rw [h, reg_wall, zero_div]
  have hx : x ∈ Ioo 0 m.alpha :=
    ⟨hc.1.lt_of_ne (wall A).symm, hc.2.lt_of_ne (by simpa only [ang_B, sub_zero] using wall B)⟩
  refine ⟨x, hx, fun z hz => (inv_le_inv₀ (hm.V_pos hz) (hm.V_pos hx)).mp ?_⟩
  rw [← eq hz, ← eq hx]
  exact max (Ioo_subset_Icc_self hz)

omit hm in
private theorem critical (h : θ ∈ Ioo 0 m.alpha)
    (mn : IsMinOn m.V (Ioo 0 m.alpha) θ) : m.V' θ = 0 :=
  (mn.isLocalMin (isOpen_Ioo.mem_nhds h)).deriv_eq_zero

private theorem euler : m.theta A ∈ Ioo 0 m.alpha ∧ m.V' (m.theta A) = 0 := by
  obtain ⟨x, hx, mn⟩ := hm.exists_min
  exact Classical.epsilon_spec (p := fun θ => θ ∈ Ioo 0 m.alpha ∧ m.V' θ = 0)
    ⟨x, hx, critical hx mn⟩

theorem theta_mem (D : Wall) : m.theta D ∈ Ioo 0 m.alpha :=
  m.ang_mem_Ioo D hm.euler.1

theorem theta_pos (D : Wall) : 0 < m.theta D := (hm.theta_mem D).1
theorem theta_lt (D : Wall) : m.theta D < m.alpha := (hm.theta_mem D).2

theorem cos_theta_pos (D : Wall) : 0 < cos (m.theta D) :=
  hm.cos_pos (Ioo_subset_Icc_self (hm.theta_mem D))

theorem sin_theta_pos (D : Wall) : 0 < sin (m.theta D) := hm.sin_pos (hm.theta_mem D)
theorem tan_theta_pos (D : Wall) : 0 < tan (m.theta D) := hm.tan_pos (hm.theta_mem D)

theorem V'_theta : m.V' (m.theta A) = 0 := hm.euler.2

theorem eq_theta (h : θ ∈ Ioo 0 m.alpha) (hz : m.V' θ = 0) : θ = m.theta A :=
  hm.strictMonoOn_V'.injOn h (hm.theta_mem A) (hz.trans hm.V'_theta.symm)

theorem V'_neg (h : θ ∈ Ioo 0 m.alpha) (hlt : θ < m.theta A) : m.V' θ < 0 :=
  (hm.strictMonoOn_V' h (hm.theta_mem A) hlt).trans_eq hm.V'_theta

theorem V'_pos (h : θ ∈ Ioo 0 m.alpha) (hlt : m.theta A < θ) : 0 < m.V' θ :=
  hm.V'_theta.symm.trans_lt (hm.strictMonoOn_V' (hm.theta_mem A) h hlt)

theorem V'_neg_side (D : Wall) (h : θ ∈ Ioo 0 m.alpha) (hlt : m.ang D θ < m.theta D) :
    D.sgn * m.V' θ < 0 := by
  cases D
  · rw [sgn_A, one_mul]
    exact hm.V'_neg h hlt
  · rw [sgn_B, neg_one_mul, neg_lt_zero]
    apply hm.V'_pos h
    exact (sub_lt_sub_iff_left m.alpha).mp hlt

theorem star_pos : 0 < m.star := hm.V_pos (hm.theta_mem A)
theorem bStar_pos : 0 < m.bStar := sqrt_pos.2 (mul_pos zero_lt_two hm.star_pos)
theorem bStar_sq : m.bStar ^ 2 = 2 * m.star :=
  sq_sqrt (mul_pos zero_lt_two hm.star_pos).le

theorem star_le (h : θ ∈ Ioo 0 m.alpha) : m.star ≤ m.V θ := by
  obtain ⟨x, hx, mn⟩ := hm.exists_min
  obtain rfl := hm.eq_theta hx (critical hx mn)
  exact mn h

theorem star_lt (h : θ ∈ Ioo 0 m.alpha) (hne : θ ≠ m.theta A) : m.star < m.V θ := by
  refine (hm.star_le h).lt_of_ne fun he => hne (hm.eq_theta h (critical h ?_))
  exact fun _ hx => he.symm.trans_le (hm.star_le hx)

/-! ## Analyticity of the Euler shape -/

private theorem analyticAt_theta_A : AnalyticAt ℝ (fun n : Wedge => n.theta A) m := by
  have mem := hm.theta_mem A
  obtain ⟨g, hg, eq, ev⟩ := implicit_analytic
    (hm.analyticAt_V' mem) (hm.V''_pos mem).ne'
  have lo : 0 < g m := eq.symm ▸ mem.1
  have hi : g m < m.alpha := eq.symm ▸ mem.2
  apply hg.congr
  filter_upwards [hm.eventually, ev, hg.continuousAt.eventually (lt_mem_nhds lo),
    hg.continuousAt.eventually_lt hm.analyticAt_alpha.continuousAt hi] with n hn he l u
  exact hn.eq_theta ⟨l, u⟩ (he.trans hm.V'_theta)

theorem analyticAt_theta (D : Wall) : AnalyticAt ℝ (fun n : Wedge => n.theta D) m :=
  (hm.analyticAt_ang D _).comp_of_eq (analyticAt_id.prod hm.analyticAt_theta_A) rfl

theorem analyticAt_star : AnalyticAt ℝ star m :=
  (hm.analyticAt_V (hm.theta_mem A)).comp_of_eq
    (analyticAt_id.prod hm.analyticAt_theta_A) rfl

theorem analyticAt_bStar : AnalyticAt ℝ bStar m :=
  analytic_sqrt (analyticAt_const.mul hm.analyticAt_star) (mul_pos zero_lt_two hm.star_pos)

theorem analyticAt_nu : AnalyticAt ℝ nu m := by
  have a := (hm.analyticAt_V'' (hm.theta_mem A)).comp_of_eq
    (analyticAt_id.prod hm.analyticAt_theta_A) rfl
  exact ((a.div hm.analyticAt_star hm.star_pos.ne').sub analyticAt_const).div
    analyticAt_const two_ne_zero

theorem V''_theta : m.V'' (m.theta A) = (1 + 2 * m.nu) * m.star := by
  rw [← div_eq_iff hm.star_pos.ne', nu]
  ring

/-! ## Geometry behind the trace and gap equations

The Gram products of the gap linear forms, using radial and angular axes.
The two neighbouring gaps have product -1/b; squared lengths 1/b+1/c
and 1/b+1/a.
-/

omit hm in
private theorem cancel_inv_add {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y * (x⁻¹ + y⁻¹) = x + y := by
  rw [mul_add, mul_right_comm, mul_inv_cancel₀ hx, one_mul, mul_assoc, mul_inv_cancel₀ hy,
    mul_one, add_comm]

theorem gram_gap (D : Wall) (θ : ℝ) :
    m.gap D θ * m.gap D θ + m.gap' D θ * m.gap' D θ =
      (m 1)⁻¹ + (m.mass D.other)⁻¹ := by
  rw [← sq, ← sq, gap, gap', div_pow, div_pow, ← add_div, mul_pow, sgn_sq, mul_one,
    sin_sq_add_cos_sq, sq_sqrt (hm.mu_pos D).le, mu, one_div, inv_div,
    div_eq_iff (mul_ne_zero (hm 1).ne' (hm.mass_pos _).ne'), mul_comm (_ + _)]
  exact (cancel_inv_add (hm 1).ne' (hm.mass_pos _).ne').symm

theorem gram_cross (D : Wall) (θ : ℝ) :
    m.gap D.other θ * m.gap D θ + m.gap' D.other θ * m.gap' D θ = -(m 1)⁻¹ := by
  rw [gap, gap, gap', gap', div_mul_div_comm, div_mul_div_comm, ← add_div]
  have sg : D.other.sgn * D.sgn = -1 := by rw [sgn_other, neg_mul, ← sq, sgn_sq]
  rw [mul_mul_mul_comm _ D.other.sgn, sg, mul_neg_one, ← sub_eq_add_neg, ← neg_sub,
    ← cos_add, ang_other, sub_add_cancel, hm.cos_alpha_mu D]
  rw [div_eq_iff (mul_ne_zero (hm.sqrt_mu_pos _).ne' (hm.sqrt_mu_pos _).ne'), neg_mul,
    div_eq_mul_inv]
  ac_rfl

theorem gram_span_gap (D : Wall) (θ : ℝ) :
    m.span θ * m.gap D θ + m.span' θ * m.gap' D θ = (m.mass D.other)⁻¹ := by
  rw [m.span_eq D, m.span'_eq D, add_mul, add_mul, add_add_add_comm, hm.gram_gap,
    hm.gram_cross, add_right_comm, add_neg_cancel, zero_add]

theorem gram_span (D : Wall) (θ : ℝ) :
    m.span θ * m.span θ + m.span' θ * m.span' θ =
      (m.mass D)⁻¹ + (m.mass D.other)⁻¹ := by
  conv_lhs =>
    lhs; rhs; rw [m.span_eq D]
  conv_lhs =>
    rhs; rhs; rw [m.span'_eq D]
  rw [mul_add, mul_add, add_add_add_comm, hm.gram_span_gap, hm.gram_span_gap, other_other,
    add_comm]

omit hm in
private theorem split (a b c d e f : ℝ) :
    (a + b + c) + (d + e + f) = (a + d) + (b + e) + (c + f) := by ac_rfl

omit hm in
private theorem trace_term {x y g g' : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (h : g * g + g' * g' = x⁻¹ + y⁻¹) :
    x * y / g + recp'' (x * y) g g' = 2 * ((x + y) / g ^ 3) := by
  rw [← cancel_inv_add hx hy, ← h, recp'']
  field_simp
  ring

/-- Potential plus angular second derivative is twice the trace of attraction. -/
theorem V_add_second (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ + m.V'' θ = 2 * (
      (m 1 + m.mass D.other) / m.gap D θ ^ 3 +
      (m 1 + m.mass D) / m.gap D.other θ ^ 3 +
      (m.mass D + m.mass D.other) / m.span θ ^ 3) := by
  have bin (W : Wall) := trace_term (hm 1).ne' (hm.mass_pos W.other).ne'
    (hm.gap_pos W h).ne' (hm.gram_gap W θ)
  have nb := bin D.other
  rw [other_other] at nb
  have far := trace_term (hm.mass_pos D).ne' (hm.mass_pos D.other).ne'
    (hm.span_pos (Ioo_subset_Icc_self h)).ne' (hm.gram_span D θ)
  rw [m.V_eq D, hm.V''_eq D h, split, bin D, nb, far, ← mul_add, ← mul_add]

theorem trace (D : Wall) :
    (1 + m.nu) * m.star =
      (m 1 + m.mass D.other) / m.gap D (m.theta A) ^ 3 +
      (m 1 + m.mass D) / m.gap D.other (m.theta A) ^ 3 +
      (m.mass D + m.mass D.other) / m.span (m.theta A) ^ 3 := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← hm.V_add_second D (hm.theta_mem A), hm.V''_theta, star]
  ring

omit hm in
private theorem force_term {g : ℝ} (hg : g ≠ 0) (a g' z z' : ℝ) :
    a / g * z - recp' a g g' * z' = a * (g * z + g' * z') / g ^ 2 := by
  unfold recp'
  field_simp
  ring

omit hm in
private theorem split_force (a b c d e f z z' : ℝ) :
    (a + b + c) * z - (d + e + f) * z' =
      (a * z - d * z') + (b * z - e * z') + (c * z - f * z') := by ring

/-- Negative force projected onto a binary gap. -/
theorem gap_force (D : Wall) (h : θ ∈ Ioo 0 m.alpha) :
    m.V θ * m.gap D θ - m.V' θ * m.gap' D θ =
      (m 1 + m.mass D.other) / m.gap D θ ^ 2 -
      m.mass D * (1 / m.gap D.other θ ^ 2 - 1 / m.span θ ^ 2) := by
  rw [m.V_eq D, hm.V'_eq D h, split_force, force_term (hm.gap_pos D h).ne',
    force_term (hm.gap_pos D.other h).ne',
    force_term (hm.span_pos (Ioo_subset_Icc_self h)).ne',
    hm.gram_gap, hm.gram_cross, hm.gram_span_gap,
    cancel_inv_add (hm 1).ne' (hm.mass_pos _).ne', mul_neg, mul_right_comm (m 1),
    mul_inv_cancel₀ (hm 1).ne', one_mul, mul_inv_cancel_right₀ (hm.mass_pos _).ne']
  ring

theorem gap_euler (D : Wall) :
    m.star * m.gap D (m.theta A) =
      (m 1 + m.mass D.other) / m.gap D (m.theta A) ^ 2 -
      m.mass D * (1 / m.gap D.other (m.theta A) ^ 2 - 1 / m.span (m.theta A) ^ 2) := by
  rw [← hm.gap_force D (hm.theta_mem A), hm.V'_theta, zero_mul, sub_zero]
  rfl

end Pos

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
