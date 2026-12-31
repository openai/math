module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rectangle division

P1 scalar:division and the single-pulse variant of modes:pulse, in continuous-function
form (applied after smoothing with a test).

If `q * f = 0` and f grows strictly slower than the pulse exponent, then f vanishes.
Factor out one rectangle at a time: the integral identity gives periodicity after
exponential scaling, by differentiating a sliding interval.

If instead we know all widths, use boundedness after averaging against any rectangle
autocorrelation to obtain uniqueness; then approximate identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory Filter Complex Set Convolution
open scoped Topology

def ExpBound (a : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (a*|x|)

variable {a : ℝ} {f g : ℝ → ℂ}

local notation "B" => ContinuousLinearMap.mul ℂ ℂ

lemma convolution_assoc_short (hf : Continuous f) (hg : Integrable g) (hg' : HasCompactSupport g)
    {h : ℝ → ℂ} (hh : Integrable h) (hh' : HasCompactSupport h) :
    (f ⋆[B] g) ⋆[B] h = f ⋆[B] (g ⋆[B] h) := by
  ext1 x
  exact convolution_assoc B B B B mul_assoc hf.aestronglyMeasurable
    hg.aestronglyMeasurable hh.aestronglyMeasurable
    (Eventually.of_forall (hg'.convolutionExists_right_of_continuous_left _
      hf hg.locallyIntegrable)) (hg.norm.ae_convolution_exists _ hh.norm)
    ((hg'.norm.convolution _ hh'.norm).convolutionExists_right_of_continuous_left _
      hf.norm (hg.norm.integrable_convolution _ hh.norm).locallyIntegrable x)

namespace ExpBound

lemma of_bound (ha : 0 ≤ a) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) : ExpBound a f :=
  let hC := (norm_nonneg _).trans (h 0)
  ⟨C, hC, fun x => (h x).trans (le_mul_of_one_le_right hC
    (Real.one_le_exp (mul_nonneg ha (abs_nonneg _))))⟩

lemma sub (hf : ExpBound a f) (hg : ExpBound a g) : ExpBound a (f-g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, fun x => ?_⟩
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hf x) (hg x))

lemma reflect (hf : ExpBound a f) : ExpBound a (fun x => f (-x)) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun x => by simpa using hf (-x)⟩

lemma convolution (hf : ExpBound a f) (ha : 0 ≤ a)
    (hg : Integrable g) (hk : HasCompactSupport g) : ExpBound a (f ⋆[B] g) := by
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨(∫ y, ‖g y‖) * (C * Real.exp (a * R)), by positivity, fun x => ?_⟩
  rw [convolutionC_comm, convolution_def, mul_assoc, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.norm.mul_const _)
  refine Eventually.of_forall fun y => ?_
  change ‖g y * f (x-y)‖ ≤ _
  by_cases hy : g y = 0
  · simp [hy]
  rw [norm_mul, mul_assoc, ← Real.exp_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((hf _).trans ?_) (norm_nonneg _)
  have hy : |y| ≤ R := by simpa using hR (subset_tsupport g hy)
  gcongr
  linarith [abs_sub (x) y]

variable {r u : ℝ}

private def scaled (r : ℝ) (f : ℝ → ℂ) (x : ℝ) := f x * Real.exp (-r*x)

private def primitive (r : ℝ) (f : ℝ → ℂ) (x : ℝ) := ∫ y in 0..x, scaled r f y

private lemma scaled_continuous (hc : Continuous f) (r : ℝ) : Continuous (scaled r f) := by
  unfold scaled; fun_prop

private lemma primitive_deriv (hc : Continuous f) (r x : ℝ) :
    HasDerivAt (primitive r f) (scaled r f x) x :=
  let h := scaled_continuous hc r
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

private def rect (r u x : ℝ) : ℂ := pulse r u x

private lemma primitive_diff (hc : Continuous f) (hu : 0 < u) (r x : ℝ) :
    primitive r f x - primitive r f (x-u) =
      (f ⋆[B] rect r u) x * Real.exp (-r*x) := by
  have h := scaled_continuous hc r
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (h.intervalIntegrable ..)
    (h.intervalIntegrable ..), intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc,
    convolution_def, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  change _ = f y * (pulse r u (x-y) : ℂ) * _
  have e : x-y ∈ Icc 0 u ↔ y ∈ Icc (x-u) x := by simp; constructor <;> grind
  by_cases hy : y ∈ Icc (x-u) x
  · rw [indicator_of_mem hy, scaled, pulse, indicator_of_mem (e.mpr hy),
      mul_assoc, ← ofReal_mul, ← Real.exp_add]
    ring_nf
  · simp [hy, pulse, e]

private lemma rect_continuous (hc : Continuous f) (hu : 0 < u) (r : ℝ) :
    Continuous (f ⋆[B] rect r u) := by
  have e : f ⋆[B] rect r u =
      fun x => (primitive r f x - primitive r f (x-u)) / Real.exp (-r*x) := by
    ext x
    rw [primitive_diff hc hu, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  have hp : Continuous (primitive r f) :=
    continuous_iff_continuousAt.mpr fun x => (primitive_deriv hc r x).continuousAt
  rw [e]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private lemma scaled_tendsto (hf : ExpBound a f) (hr : a < r) :
    Tendsto (scaled r f) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hf
  have ht : Tendsto (fun x => (a-r)*x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have ht' : Tendsto (fun x => C * Real.exp ((a-r)*x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp ht).const_mul C
  refine squeeze_zero_norm' ?_ ht'
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [scaled, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, abs_of_nonneg hx, ← add_mul, sub_eq_add_neg]

private lemma rect_division (hf : ExpBound a f) (hc : Continuous f)
    (hr : a < r) (hu : 0 < u) (h : f ⋆[B] rect r u = 0) : f = 0 := by
  have pe : (fun x => primitive r f (x+u)) = primitive r f := by
    ext x
    simpa [h, sub_eq_zero] using primitive_diff hc hu r (x+u)
  have per : Function.Periodic (scaled r f) u := by
    intro x
    have e : HasDerivAt (fun x => primitive r f (x+u)) (scaled r f (x+u)) x := by
      simpa [Function.comp_def] using ((primitive_deriv hc r (x+u)).scomp x ((hasDerivAt_id' x).add_const u))
    rw [pe] at e
    exact e.unique (primitive_deriv hc r x)
  ext1 x
  have he : scaled r f x = 0 := by
    have ht : Tendsto (fun n : ℕ => x + n*u) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hu)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (per.nat_mul n x).symm))
      ((hf.scaled_tendsto hr).comp ht)
  exact (mul_eq_zero.mp he).resolve_right (ofReal_ne_zero.mpr (Real.exp_ne_zero _))

lemma pulseCorr_division (hf : ExpBound a f) (ha : 0 ≤ a) (hc : Continuous f)
    (hr : a < r) (hu : 0 < u) (h : f ⋆[B] (fun x => (pulseCorr r u x : ℂ)) = 0) : f = 0 := by
  let p := rect r u
  let g := f ⋆[B] p
  let j x := p (-x)
  have e : (fun x => (pulseCorr r u x : ℂ)) = p ⋆[B] j := by
    ext1 x
    rw [← pulseCorr_neg, pulseCorr, ← integral_complex_ofReal, convolution_def]
    simp [p,j,rect,sub_eq_add_neg]
  have hi : Integrable p := (pulse_integrable ..).ofReal
  have hk : HasCompactSupport p := (pulse_hasCompactSupport ..).comp_left ofReal_zero
  rw [e, ← convolution_assoc_short hc hi hk hi.comp_neg
    (hk.comp_homeomorph (Homeomorph.neg _))] at h
  change g ⋆[B] j = 0 at h
  have hg := hf.convolution ha hi hk
  have h' : (fun x => g (-x)) ⋆[B] p = 0 := by
    ext1 x
    rw [convolution_def, ← integral_neg_eq_self]
    simpa [convolution_def, j, add_comm, sub_eq_add_neg] using congrFun h (-x)
  have hg0 := hg.reflect.rect_division
    ((rect_continuous hc hu r).comp continuous_neg) hr hu h'
  apply hf.rect_division hc hr hu
  exact funext fun x => by simpa using congrFun hg0 (-x)

end ExpBound

lemma pulseCorr_division_all {r u : ℝ} (hc : Continuous f)
    (hr : 0 < r) (hu : 0 < u) (h : f ⋆[B] (fun x => (pulseCorr r u x : ℂ)) = 0)
    (hb : ∀ v, 0 < v → ExpBound 0 (f ⋆[B] (fun x => (pulseCorr r v x : ℂ)))) :
    f = 0 := by
  let q v x := (pulseCorr r v x : ℂ)
  have hk v : HasCompactSupport (q v) := pulseCorr_hasCompactSupportC ..
  have hq v : Continuous (q v) := by unfold q; fun_prop
  have hi v := (hq v).integrable_of_hasCompactSupport (hk v) (μ := volume)
  have H v (hv : 0 < v) : f ⋆[B] q v = 0 := by
    apply (hb v hv).pulseCorr_division le_rfl _ hr hu
    · change (f ⋆[B] q v) ⋆[B] q u = 0
      change f ⋆[B] q u = 0 at h
      rw [convolution_assoc_short hc (hi v) (hk v) (hi u) (hk u), convolutionC_comm (q v),
        ← convolution_assoc_short hc (hi u) (hk u) (hi v) (hk v), h]
      ext1; simp [convolution_def]
    · exact (hk v).continuous_convolution_right _ hc.locallyIntegrable (hq v)
  ext1 x
  by_contra hne
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hne
  obtain ⟨v,hv,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.tendsto x) (Metric.ball_mem_nhds _ (half_pos hpos)))
  have hs : ‖∫ y, q v y * f x - q v y * f (x-y)‖ ≤
      (∫ y, pulseCorr r v y) * (‖f x‖/2) := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((pulseCorr_integrable ..).mul_const _)
      (Eventually.of_forall fun y => ?_)
    rw [← mul_sub, norm_mul, show ‖q v y‖ = pulseCorr r v y from by
      simp [q, abs_of_nonneg (pulseCorr_nonneg ..)]]
    by_cases hy : pulseCorr r v y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ (pulseCorr_nonneg ..)
    rw [← dist_eq_norm, dist_comm]
    apply le_of_lt
    apply hδ
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using pulseCorr_support r v hy
  have h0 : (∫ y, q v y * f (x-y)) = 0 := by
    change (q v ⋆[B] f) x = 0; rw [convolutionC_comm, H v hv]; rfl
  have hz : 0 < ∫ y, pulseCorr r v y := by
    rw [integral_pulseCorr]
    exact pulsePower_pos hr hv 0
  have hm : Integrable (fun y => q v y * f (x-y)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hk v).mul_right
  rw [integral_sub ((hi v).mul_const _) hm, h0, sub_zero, integral_mul_const, norm_mul] at hs
  simp only [q, integral_complex_ofReal, norm_real, Real.norm_eq_abs, abs_of_pos hz] at hs
  exact (mul_lt_mul_of_pos_left (half_lt_self hpos) hz).not_ge hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections
