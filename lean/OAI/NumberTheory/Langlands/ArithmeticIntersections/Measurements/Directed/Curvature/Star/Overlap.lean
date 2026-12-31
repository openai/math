module

public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import OAI.NumberTheory.Langlands.Tensor.Gaussian
import OAI.Probability.Langlands.GaussianDensity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star.Angular
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Mean width estimates for star recovery

We combine exact angular overlap with a vertical triangle area bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star

open Probability.Langlands

open Tensor _root_.MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ins [DecidableEq E] (x : E) (s : Finset E) (h : s.Nonempty) (u : E) :
    suppFun (insert x s) u = max ⟪u,x⟫ (suppFun s u) := by
  simp [suppFun, h, Finset.sup'_insert h]

private theorem sgl (x u : E) : suppFun {x} u = ⟪u,x⟫ := by
  simp [suppFun]

variable [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E]

private theorem integ (s : Finset E) : Integrable (suppFun s) (stdGaussian E) := by
  classical
  induction s using Finset.induction with
  | empty => simp [show @suppFun E _ _ ∅ = 0 by ext; simp [suppFun]]
  | @insert x s _ ih =>
    have j : Integrable (fun u => ⟪u,x⟫) (stdGaussian E) :=
      IsGaussian.integrable_id.inner_const _
    rcases s.eq_empty_or_nonempty with rfl|h
    · simpa [funext (sgl x)]
    · rw [funext (ins x s h)]
      exact j.sup ih

end

open Real

@[expose] public def pt (x : E) (t : ℝ) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (x,t)

private theorem vertical {m h : ℝ} (hm : 0 ≤ m) (hp : 0 < h) :
    √(2*π) * (∫ t, max 0 (m - h*|t|) ∂(stdGaussian ℝ)) ≤ m ^ 2 / h := by
  let b := m / h
  have hb : 0 ≤ b := by unfold b; positivity
  let f := fun t => max 0 (m - h*|t|)
  have c : Continuous f := by unfold f; fun_prop
  have even : (∫ t in -b..0, f t) = ∫ t in 0..b, f t := by
    simpa [f] using (intervalIntegral.integral_comp_neg f (a := 0) (b := b)).symm
  have half : (∫ t in 0..b, f t) = m ^ 2 / h / 2 := by
    trans ∫ t in 0..b, m - h*t
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb]
      rintro t ⟨ht,ht'⟩
      unfold f
      rw [abs_of_nonneg ht, max_eq_right]
      linarith [(le_div_iff₀ hp).mp ht']
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
    unfold b
    field_simp
    ring
  have whole : (∫ t in Set.Icc (-b) b, f t) = m ^ 2 / h := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -b ≤ b by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0)
        (c.intervalIntegrable _ _), even, half, add_halves]
  change √(2*π) * (∫ t, f t ∂(stdGaussian ℝ)) ≤ _
  rw [← whole, stdGaussian_density,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_const_mul]
  simp only [smul_eq_mul, Module.finrank_self, pow_one]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-b) b)]
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by
      have : 0 ≤ f t := le_max_left ..
      dsimp; positivity)) c.integrableOn_Icc
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp
    rw [ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
      mul_div_cancel₀ _ (by positivity)]
    exact mul_le_of_le_one_left (le_max_left ..)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · intro t ht
    have htb : b < |t| := lt_of_not_ge (fun hh => ht (abs_le.mp hh))
    have : f t = 0 := max_eq_left (by linarith [(div_lt_iff₀ hp).mp htb])
    simp [this]

private lemma support_eq (a h t x y : ℝ) (hp : 0 < h) :
    max a (max (a + h*t) (max (a + (1/2)*x + (h/2)*t) (a + (1/2)*y + (h/2)*t))) -
      max a (a + h*t) =
      max 0 (max 0 (max x y) - h*|t|) / 2 := by
  rw [show h*|t| = |h*t| by rw [abs_mul, abs_of_pos hp], show h/2*t = h*t/2 by ring]
  generalize h*t = b
  grind

public theorem canopy [DecidableEq (WithLp 2 (E × ℝ))]
    (a x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) (dot : ⟪x,y⟫ = cos θ) {h : ℝ} (hp : 0 < h) :
    h * (meanWidth {pt a 0, pt a h, pt (a + (1/2:ℝ) • x) (h/2), pt (a + (1/2:ℝ) • y) (h/2)} -
      meanWidth {pt a 0, pt a h}) ≤ (1 - (π - θ - sin θ) / (2 * π)) / 2 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let s : Finset (WithLp 2 (E × ℝ)) :=
    {pt a 0, pt a h, pt (a + (1/2:ℝ) • x) (h/2), pt (a + (1/2:ℝ) • y) (h/2)}
  let p : Finset (WithLp 2 (E × ℝ)) := {pt a 0, pt a h}
  let f (z : E × ℝ) := max 0 (rayMax x y z.1 - h * |z.2|)
  have eq (u : E) (t : ℝ) :
      suppFun s (WithLp.toLp 2 (u,t)) - suppFun p (WithLp.toLp 2 (u,t)) = f (u,t)/2 := by
    simpa [s,p,f,rayMax,ins,sgl,pt,WithLp.prod_inner_apply,inner_add_right,
      real_inner_smul_right] using support_eq ⟪u,a⟫ h t ⟪u,x⟫ ⟪u,y⟫ hp
  have int : Integrable (fun u => suppFun s u - suppFun p u)
      (stdGaussian (WithLp 2 (E × ℝ))) := (integ s).sub (integ p)
  rw [stdGaussian_prod] at int
  change h * (meanWidth s - meanWidth p) ≤ _
  rw [meanWidth_eq, meanWidth_eq, ← mul_sub, ← integral_sub (integ _) (integ _),
    stdGaussian_prod, integral_map (by fun_prop) int.aestronglyMeasurable,
    integral_prod]
  · simp_rw [eq, integral_div]
    rw [← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by norm_num), ← gaussian_angular hx hy hθ dot,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => ?_))
      (ray_integrable hx hy) (Filter.Eventually.of_forall (fun u => ?_))
    · exact mul_nonneg hp.le (mul_nonneg (by positivity)
        (integral_nonneg fun t => show 0 ≤ f (u,t) from le_max_left ..))
    · dsimp
      rw [mul_comm h, ← le_div_iff₀ hp]
      exact vertical (m := rayMax x y u) (le_max_left ..) hp
  · exact int.comp_measurable (by fun_prop)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star
