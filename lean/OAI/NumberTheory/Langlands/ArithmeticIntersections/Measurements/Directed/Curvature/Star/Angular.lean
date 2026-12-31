module

public import OAI.Probability.Langlands.StandardOrZero

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Gaussian angular overlap

For a pair of standard Gaussians of correlation `cos θ`, compute the expected
square of their positive maximum. Average rotated frames in an auxiliary plane;
this avoids a Jacobian computation and handles parallel vectors too.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star

open MeasureTheory.Langlands Probability.Langlands

open Real _root_.MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

private abbrev Plane := WithLp 2 (ℝ × ℝ)

private def dir (t : ℝ) : Plane := WithLp.toLp 2 (cos t, sin t)

private def wave (θ t : ℝ) := (max 0 (max (cos (t - θ/2)) (cos (t + θ/2)))) ^ 2

private theorem angular (θ : ℝ) (h : θ ∈ Set.Icc 0 π) :
    (∫ t in -π..π, wave θ t) = π - (π - θ - sin θ) / 2 := by
  rcases h with ⟨hθ,hθ'⟩
  let b := π/2 + θ/2
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ π := by unfold b; linarith
  have c : Continuous (wave θ) := by unfold wave; fun_prop
  have even (t : ℝ) : wave θ (-t) = wave θ t := by
    simp only [cos_neg, wave, show -t - θ/2 = -(t+θ/2) by ring,
      show -t + θ/2 = -(t-θ/2) by ring, max_comm]
  have half : (∫ t in -π..0, wave θ t) = ∫ t in 0..π, wave θ t := by
    simpa [even] using (intervalIntegral.integral_comp_neg (wave θ) (a := 0) (b := π)).symm
  have lead {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
      wave θ t = (max 0 (cos (t - θ/2))) ^ 2 := by
    unfold wave
    rw [max_eq_left (a := cos _)]
    rw [cos_add, cos_sub]
    have h1 := sin_nonneg_of_nonneg_of_le_pi ht ht'
    have h2 : 0 ≤ sin (θ/2) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    linarith [mul_nonneg h1 h2]
  have left : (∫ t in 0..b, wave θ t) = ∫ t in -(θ/2)..π/2, cos t ^ 2 := by
    rw [show -(θ/2) = 0 - θ/2 by ring, show π/2 = b - θ/2 by unfold b; ring,
      ← intervalIntegral.integral_comp_sub_right (fun t => cos t ^ 2)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb]
    rintro t ⟨ht,ht'⟩
    rw [lead ht (ht'.trans hb'), max_eq_right]
    unfold b at ht'
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have right : (∫ t in b..π, wave θ t) = ∫ _t in b..π, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb']
    rintro t ⟨ht,ht'⟩
    rw [lead (hb.trans ht) ht', max_eq_left]
    · norm_num
    unfold b at ht
    exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0)
    (c.intervalIntegrable _ _), half,
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ b)
      (c.intervalIntegrable _ _), left, right, integral_cos_sq]
  have := sin_two_mul (θ/2)
  rw [show 2 * (θ/2) = θ by ring] at this
  simp
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] public def rayMax (x y u : E) : ℝ := max 0 (max ⟪u,x⟫ ⟪u,y⟫)

private def sweep (θ : ℝ) (u : Plane) (t : ℝ) : ℝ :=
  rayMax (dir (t - θ/2)) (dir (t + θ/2)) u ^ 2

private theorem orbit (θ : ℝ) (h : θ ∈ Set.Icc 0 π) (u : Plane) :
    (∫ t in -π..π, sweep θ u t) = ‖u‖ ^ 2 * (π - (π - θ - sin θ) / 2) := by
  let z : ℂ := ⟨u.fst,u.snd⟩
  have hn : ‖z‖ = ‖u‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, WithLp.prod_norm_eq_of_L2]
    simp [z, sq]
  have dot (t : ℝ) : ⟪u,dir t⟫ = ‖u‖ * cos (t - z.arg) := by
    rw [cos_sub, mul_add, ← hn, mul_left_comm _ (cos t), mul_left_comm _ (sin t),
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    simp [dir, WithLp.prod_inner_apply, z]
  have eq (t : ℝ) : sweep θ u t = ‖u‖ ^ 2 * wave θ (t - z.arg) := by
    unfold wave sweep rayMax
    rw [dot, dot, sub_right_comm, add_sub_right_comm, ← mul_pow,
      mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  have per : Function.Periodic (wave θ) (2 * π) := by
    intro t
    unfold wave
    rw [add_sub_right_comm, add_right_comm _ _ (θ/2), cos_add_two_pi, cos_add_two_pi]
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    show π - z.arg = -π - z.arg + 2 * π by ring,
    per.intervalIntegral_add_eq _ (-π), show -π + 2 * π = π by ring, angular θ h]

private lemma dir_inner (t s : ℝ) : ⟪dir t,dir s⟫ = cos (s - t) := by
  simp [dir, WithLp.prod_inner_apply, cos_sub]

private lemma dir_norm (t : ℝ) : ‖dir t‖ = 1 := by
  have := dir_inner t t
  rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at this
  nlinarith [norm_nonneg (dir t)]

private lemma ray_bound {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u : E) :
    ‖rayMax x y u ^ 2‖ ≤ ‖u‖ ^ 2 := by
  rw [norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (le_max_left ..)
  refine max_le (norm_nonneg _) (max_le ?_ ?_)
  · exact (le_abs_self _).trans (by simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) u x)
  · exact (le_abs_self _).trans (by simpa [hy] using norm_inner_le_norm (𝕜 := ℝ) u y)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem radial_integrable : Integrable (fun u => ‖u‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_id _ 2 (by simp)).norm.integrable_sq

public theorem ray_integrable {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Integrable (fun u => rayMax x y u ^ 2) (stdGaussian E) :=
  radial_integrable.mono' (by unfold rayMax; fun_prop)
    (Filter.Eventually.of_forall (ray_bound hx hy))

private theorem radial : (∫ u, ‖u‖ ^ 2 ∂(stdGaussian Plane)) = 2 := by
  let μ := stdGaussian Plane
  have eq (u : Plane) : ‖u‖ ^ 2 = ⟪dir 0,u⟫ ^ 2 + ⟪dir (π/2),u⟫ ^ 2 := by
    rw [WithLp.prod_norm_eq_of_L2, sq_sqrt (by positivity)]
    simp [dir, WithLp.prod_inner_apply]
  have mean (t : ℝ) : (∫ u, ⟪dir t,u⟫ ^ 2 ∂μ) = 1 := by
    have := variance_dual_stdGaussian (innerSL ℝ (dir t))
    rw [variance_of_integral_eq_zero (by fun_prop)
      (integral_strongDual_stdGaussian _), innerSL_apply_norm, dir_norm, one_pow] at this
    exact this
  have int (t : ℝ) : Integrable (fun u => ⟪dir t,u⟫ ^ 2) μ := by
    by_contra h
    have := mean t
    rw [integral_undef h] at this
    norm_num at this
  simp_rw [eq]
  rw [integral_add (int _) (int _), mean, mean]
  norm_num

private def pairLaw (x y : E) : Measure Plane :=
  mapOrZero (fun u => WithLp.toLp 2 (⟪u,x⟫,⟪u,y⟫)) (stdGaussianOrZero E)

private lemma pairLaw_eq_map (x y : E) :
    pairLaw x y = (stdGaussian E).map (fun u => WithLp.toLp 2 (⟪u,x⟫,⟪u,y⟫)) := by
  rw [pairLaw, stdGaussianOrZero_eq, mapOrZero_eq_map (Continuous.measurable (by fun_prop)).aemeasurable]

private instance (x y : E) : IsFiniteMeasure (pairLaw x y) := by
  unfold pairLaw; infer_instance

private theorem pair_char {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : Plane) :
    charFun (pairLaw x y) t =
      Complex.exp (- ((t.fst ^ 2 + t.snd ^ 2 + 2*t.fst*t.snd*⟪x,y⟫ : ℝ) : ℂ) / 2) := by
  let z := t.fst • x + t.snd • y
  have h : ‖z‖ ^ 2 = t.fst ^ 2 + t.snd ^ 2 + 2*t.fst*t.snd*⟪x,y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm y x, hx, hy]
    ring
  rw [← h, Complex.ofReal_pow, ← charFun_stdGaussian,
    charFun_apply, pairLaw_eq_map, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  simp [z, WithLp.prod_inner_apply, inner_add_right, real_inner_smul_right]

private theorem integrate_pair (x y : E) :
    (∫ u, rayMax x y u ^ 2 ∂(stdGaussian E)) =
    ∫ t, max 0 (max t.fst t.snd) ^ 2 ∂(pairLaw x y) := by
  rw [pairLaw_eq_map, integral_map (by fun_prop) (by fun_prop)]
  rfl

public theorem gaussian_angular {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {θ : ℝ} (h : θ ∈ Set.Icc 0 π) (dot : ⟪x,y⟫ = cos θ) :
    (∫ u, rayMax x y u ^ 2 ∂(stdGaussian E)) =
      1 - (π - θ - sin θ) / (2 * π) := by
  let μ := stdGaussian Plane
  have dist (t : ℝ) : (∫ u, sweep θ u t ∂μ) = ∫ u, rayMax x y u ^ 2 ∂(stdGaussian E) := by
    have eq : pairLaw x y = pairLaw (dir (t - θ/2)) (dir (t + θ/2)) := by
      apply Measure.ext_of_charFun
      ext1
      rw [pair_char hx hy, pair_char (dir_norm _) (dir_norm _),
        dir_inner, show t + θ/2 - (t - θ/2) = θ by ring, dot]
    rw [integrate_pair x y, eq, ← integrate_pair]
    rfl
  have int : Integrable (Function.uncurry (sweep θ)) (μ.prod (volume.restrict (Set.Ioc (-π) π))) :=
    (radial_integrable.comp_fst _).mono'
      (by unfold Function.uncurry sweep dir rayMax; fun_prop)
      (Filter.Eventually.of_forall fun _ => ray_bound (dir_norm _) (dir_norm _) _)
  have hp := pi_pos
  have hp' : -π ≤ π := by linarith
  have both := integral_integral_swap int
  simp_rw [← intervalIntegral.integral_of_le hp', orbit θ h, dist] at both
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_mul_const, radial] at both
  apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity)
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star
