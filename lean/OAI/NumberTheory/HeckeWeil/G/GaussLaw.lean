module
public import OAI.NumberTheory.HeckeWeil.G.Gaussian
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Normal laws via strikes -/

open OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-- Gaussian measure with spread (std. dev.) |s|. -/
def gauss (s : ℝ) : Measure ℝ := gaussianReal 0 (s ^ 2).toNNReal

instance (s : ℝ) : IsProbabilityMeasure (gauss s) := by
  unfold gauss; infer_instance

lemma gauss_zero : gauss 0 = Measure.dirac 0 := by simp [gauss]

lemma gauss_int (s : ℝ) : Integrable (fun t => t) (gauss s) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal' _ (by simp))

lemma gauss_int_sq (s : ℝ) : Integrable (fun t => t ^ 2) (gauss s) :=
  (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

lemma gauss_second (s : ℝ) : (∫ t, t ^ 2 ∂(gauss s)) = s ^ 2 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := (s ^ 2).toNNReal)
  rw [variance_eq_integral (by fun_prop), Real.coe_toNNReal _ (sq_nonneg _)] at h
  simpa [gauss] using h

lemma gauss_scale (s c : ℝ) : (gauss s).map (c * ·) = gauss (c * s) := by
  unfold gauss
  rw [gaussianReal_map_const_mul, mul_zero, mul_pow, Real.toNNReal_mul (sq_nonneg _)]
  congr 2
  ext; simp [sq_nonneg]

lemma charFun_gauss (s t : ℝ) :
    charFun (gauss s) t = Complex.exp (-((s : ℂ) * (t : ℂ)) ^ 2 / 2) := by
  simp [gauss, charFun_gaussianReal, mul_pow, neg_div, sq_nonneg]

lemma strike_scale {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) (t : ℝ) :
    strike (μ.map (c * ·)) t = c * strike μ (t / c) := by
  rw [strike, integral_map (by fun_prop) (by fun_prop), strike, ← integral_const_mul]
  simp_rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub,
    mul_div_cancel₀ _ hc.ne']

open scoped BoundedContinuousFunction

private def stop (s t : ℝ) : ℝ →ᵇ ℝ where
  toFun x := max (x - s) 0 - max (x - t) 0
  continuous_toFun := by fun_prop
  map_bounded' := by
    use 2 * |t - s|
    intro x y
    rw [Real.dist_eq]
    have h (z : ℝ) : |max (z - s) 0 - max (z - t) 0| ≤ |t - s| := by
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by rw [show (z - s) - (z - t) = t - s by ring]) (by simp))
    exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (h x) (h y))

private lemma strike_stop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun x => x ^ 2) μ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    |strike μ s - ∫ x, stop s t x ∂μ| ≤ (∫ x, x ^ 2 ∂μ) / t := by
  have hx : Integrable (fun x => x) μ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr h).integrable (by simp)
  have hk (r : ℝ) : Integrable (fun x => max (x - r) 0) μ :=
    (hx.sub (integrable_const _)).sup (integrable_const _)
  change |strike μ s - ∫ x, max (x - s) 0 - max (x - t) 0 ∂μ| ≤ _
  rw [strike, integral_sub (hk s) (hk t), sub_sub_cancel, ← integral_div,
    abs_of_nonneg (integral_nonneg (fun x => le_max_right _ _))]
  apply integral_mono (hk t) (h.div_const _)
  intro x
  exact max_le ((le_div_iff₀ ht).mpr (by nlinarith [sq_nonneg (x - t)])) (by positivity)

/-- Gaussian convergence from characteristic functions, with strikes
using uniform boundedness of second moments. -/
lemma tendsto_strike_gauss (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, Integrable (fun x => x ^ 2) (μ n))
    {C : ℝ} (hC : ∀ᶠ n in atTop, (∫ x, x ^ 2 ∂(μ n)) ≤ C)
    {σ : ℝ} (h : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun (gauss σ) t)))
    (s : ℝ) : Tendsto (fun n => strike (μ n) s) atTop (𝓝 (strike (gauss σ) s)) := by
  have k : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => (⟨μ n, inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (𝓝 ⟨gauss σ, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr h
  have hk := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_nhds (x := C + σ ^ 2)).div_atTop tendsto_id |>.eventually_lt_const
      (half_pos hε))).exists
  filter_upwards [hC, Metric.tendsto_nhds.mp (hk (stop s t)) _ (half_pos hε)] with n hn hn'
  apply (dist_triangle4 _ _ _ _).trans_lt
  apply (add_lt_add_of_lt_of_le
    (add_lt_add_of_le_of_lt ((Real.dist_eq _ _).trans_le (strike_stop (μ n) (hi n) s ht)) hn')
    (((dist_comm _ _).trans (Real.dist_eq _ _)).trans_le
      (strike_stop _ (gauss_int_sq σ) s ht))).trans
  rw [gauss_second]
  simp only [id_eq, add_div] at ht'
  linarith [div_le_div_of_nonneg_right hn ht.le]

lemma continuous_strike_gauss (s : ℝ) :
    Continuous (fun σ => strike (gauss σ) s) := by
  apply continuous_iff_seqContinuous.mpr
  intro σ c hc
  have h' : ∀ᶠ n in atTop, (∫ x, x ^ 2 ∂(gauss (σ n))) ≤ c ^ 2 + 1 := by
    simp_rw [gauss_second]
    exact (hc.pow 2).eventually_le_const (lt_add_one _)
  refine tendsto_strike_gauss _ (fun _ => gauss_int_sq _) h' ?_ s
  intro t
  simp_rw [charFun_gauss]
  exact ((((hc.ofReal.mul_const _).pow 2).neg).div_const _).cexp

variable {X : Type*} [WBT X] {x : X}

lemma normal_iff : Normal x ↔ ∀ t, call 0 x t = strike (gauss (size x)) t := Iff.rfl

lemma isClosed_normal : IsClosed {x : X | Normal x} := by
  simp only [normal_iff, Set.ofPred_forall]
  apply isClosed_iInter
  exact fun _ => isClosed_eq (by fun_prop) ((continuous_strike_gauss _).comp continuous_size)

lemma Normal.displ_eq [LawTheory X] [StrikeAPI] (h : Normal x) :
    displ 0 x = gauss (size x) :=
  displ_unique (gauss_int _) h

lemma Normal.tight [LawTheory X] [StrikeAPI] (h : Normal x) : Tight x := by
  rw [tight_iff_second, h.displ_eq, gauss_second]

/-- Characteristic function convergence, using Mathlib.Probability.CentralLimitTheorem. -/
lemma clt_pow_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : (∫ x, x ∂μ) = 0) {σ : ℝ} (hσ : 0 < σ)
    (hm : (∫ x, x ^ 2 ∂μ) = σ ^ 2) (t : ℝ) :
    Tendsto (fun n : ℕ => charFun μ ((√n)⁻¹ * t) ^ n) atTop
      (𝓝 (charFun (gauss σ) t)) := by
  rw [charFun_gauss, ← Complex.ofReal_mul]
  apply (tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := (σ⁻¹ * ·))
    (by fun_prop) ?_ ?_ (σ * t)).congr'
  · filter_upwards with n
    rw [charFun_map_mul, mul_left_comm σ⁻¹, inv_mul_cancel_left₀ hσ.ne']
  · rw [integral_const_mul, h0, mul_zero]
  · simp only [Pi.pow_apply, mul_pow]
    rw [integral_const_mul, hm, inv_pow, inv_mul_cancel₀ (by positivity)]

end OAI.NumberTheory.HeckeWeil.G
