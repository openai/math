module

public import OAI.Analysis.Fourier.WeightedSobolev.Heat
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-!
# From holomorphic translations to weighted norms

Take the even part of a translation orbit along one coordinate.
On the Hartley side this multiplies by a cosine. If the orbit extends
holomorphically to a disk, we can continue this identity: test against
arbitrary compact-set indicators in frequency and apply uniqueness. At a
pure imaginary argument we thus recover exponential decay.

We build a bounded linear recovery operator from finitely many such
imaginary translations. This form works well also for holomorphic dependence
on parameters.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

namespace AnalyticLift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {r : ℝ}

/-! ## Continuation along real axis -/

omit [NormedSpace ℝ E] in
theorem uniqueness [CompleteSpace E] {F G : ℂ → E} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r))
    (h : ∀ t : ℝ, |t| < r → F t = G t) :
    Set.EqOn F G (Metric.ball 0 r) := by
  refine (hF.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hr) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h : Set.MapsTo Complex.ofReal {0}ᶜ {0}ᶜ := fun _ => Complex.ofReal_ne_zero.mpr
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x := 0)).tendsto_nhdsWithin h
  apply ht.frequently
  exact ((Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht =>
    h t (by simpa using ht)⟩).filter_mono nhdsWithin_le_nhds).frequently

section
variable [CompleteSpace E] {K : Set R3}

def test (hK : IsCompact K) : SpatialL2 E →L[ℂ] E :=
  (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2
    (indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne 1)

theorem test_apply (hK : IsCompact K) (u : SpatialL2 E) :
    test hK u = ∫ ξ in K, u ξ := by
  rw [test, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hK.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (μ := volume) (p := 2)
    (hs := hK.measurableSet) (hμs := hK.measure_lt_top.ne) (c := (1 : ℂ))] with ξ h
  rw [ContinuousLinearMap.lsmul_apply, h]
  by_cases hξ : ξ ∈ K <;> simp [hξ]

variable {m : ℂ → R3 → ℂ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem loc (hm : Continuous (Function.uncurry m)) (f : SpatialL2 E) (z : ℂ) :
    LocallyIntegrable (fun ξ => m z ξ • f ξ) volume :=
  locallyIntegrable_iff.mpr fun _ hK =>
    (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK).continuousOn_smul
      (hm.comp (continuous_const.prodMk continuous_id)).continuousOn hK

theorem tested (hm : Continuous (Function.uncurry m))
    (hd : ∀ ξ, Differentiable ℂ (fun w => m w ξ))
    (f : SpatialL2 E) (hK : IsCompact K) :
    DifferentiableOn ℂ (fun z => ∫ ξ in K, m z ξ • f ξ) (Metric.ball 0 r) := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall 0 r).prod hK).exists_bound_of_continuousOn hm.continuousOn
  have hf := ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  refine Holo.differentiableOn_integral Metric.isOpen_ball
    (.of_forall fun ξ => ((hd ξ).smul (differentiable_const _)).differentiableOn)
    (fun z _ => (loc hm f z).integrableOn_isCompact hK) ?_ (hf.norm.const_mul C)
  filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ z hz
  have h := hC (z, ξ) ⟨Metric.ball_subset_closedBall hz, hξ⟩
  exact (norm_smul ..).trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Extend an L² identity from the real line, even though a priori the RHS at complex
arguments may not be L². It's locally integrable, and when tested against compact-set
indicators as holomorphic as the LHS. -/
theorem continuation (hr : 0 < r)
    (hm : Continuous (Function.uncurry m))
    (hd : ∀ ξ, Differentiable ℂ (fun w => m w ξ))
    (f : SpatialL2 E) {G : ℂ → SpatialL2 E}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r))
    (h : ∀ t : ℝ, |t| < r →
      (G t : R3 → E) =ᵐ[volume] fun ξ => m t ξ • f ξ)
    {z} (hz : z ∈ Metric.ball 0 r) :
    (G z : R3 → E) =ᵐ[volume] fun ξ => m z ξ • f ξ := by
  have hl := (Lp.memLp (G z)).locallyIntegrable (by norm_num)
  have hl' := loc hm f z
  refine (ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero'
    (hl.sub hl') ?_).mono fun _ h => sub_eq_zero.mp h
  intro K hK
  rw [integral_sub' (hl.integrableOn_isCompact hK) (hl'.integrableOn_isCompact hK),
    sub_eq_zero, ← test_apply hK]
  refine uniqueness hr ((test hK).differentiable.comp_differentiableOn hG)
    (tested hm hd f hK) (fun t ht => ?_) hz
  exact (test_apply hK _).trans (setIntegral_congr_ae hK.measurableSet
    ((h t ht).mono fun _ e _ => e))

end

/-! ## Imaginary translation -/

variable [FiniteDimensional ℝ E]

def H : SpatialL2 E →L[ℂ] SpatialL2 E :=
  { hartley (E := E) with map_smul' := hartley_smul }

omit [FiniteDimensional ℝ E] in
theorem smul_coe (t : ℝ) (x : E) : (t : ℂ) • x = t • x :=
  IsScalarTower.algebraMap_smul ℂ t x

open Derivative (path q)

def mcos (i : Fin 3) (z : ℂ) (ξ : R3) : ℂ :=
  2 * Complex.cos ((q i ξ : ℂ) * z)

def probe (i : Fin 3) (r : ℝ) (ξ : R3) : ℝ :=
  2 * Real.cosh (q i ξ * (r / 2))

variable (i : Fin 3)

omit [FiniteDimensional ℝ E] in
theorem even (t : ℝ) (f : R3 → E) (ξ : R3) :
    hartTranslate (path i t) f ξ + hartTranslate (path i (-t)) f ξ =
      mcos i t ξ • f ξ := by
  have e : mcos i t ξ = ((2 * Real.cos (q i ξ * t) : ℝ) : ℂ) := by
    simp [mcos, Complex.ofReal_cos]
  rw [e, smul_coe, hartTranslate, hartTranslate, Derivative.phase, Derivative.phase, mul_neg,
    Real.cos_neg, Real.sin_neg, neg_mul, Real.cos_neg, neg_smul, sub_neg_eq_add,
    two_mul (Real.cos _), add_smul]
  abel

theorem imaginary (r : ℝ) (ξ : R3) :
    mcos i (Complex.I * (r / 2)) ξ = probe i r ξ := by
  rw [mcos, mul_comm Complex.I, ← mul_assoc, Complex.cos_mul_I]
  simp [probe, Complex.ofReal_cosh]

def sample (r : ℝ) (g : ℂ → SpatialL2 E) :=
  g (Complex.I * (r / 2)) + g (-Complex.I * (r / 2))

theorem hart_sample (hr : 0 < r) (f : SpatialL2 E) {g : ℂ → SpatialL2 E}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (h : ∀ t : ℝ, |t| < r → (g t : R3 → E) =ᵐ[volume] fun x => f (x + path i t)) :
    (hartley (sample r g) : R3 → E) =ᵐ[volume] fun ξ => probe i r ξ • hartley f ξ := by
  have hg' : DifferentiableOn ℂ (fun z => H (g z + g (-z))) (Metric.ball 0 r) := by
    refine H.differentiable.comp_differentiableOn (hg.add (hg.comp differentiableOn_id.neg ?_))
    intro z hz
    simpa [Metric.mem_ball] using hz
  have hz : Complex.I * (r / 2) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, abs_of_pos hr] using half_lt_self hr
  rw [sample, neg_mul]
  refine (continuation (m := mcos i) hr ?_ ?_ (hartley f) hg' ?_ hz).trans
    (Eventually.of_forall fun ξ => by dsimp only; rw [imaginary, smul_coe])
  · unfold Function.uncurry mcos q
    fun_prop
  · intro ξ
    unfold mcos
    fun_prop
  · have hshift (s) (hs : |s| < r) :
        (H (g s) : R3 → E) =ᵐ[volume] hartTranslate (path i s) (hartley f) := by
      have he := Lp.ext ((h s hs).trans (shift_ae _ f).symm)
      change (hartley _ : R3 → E) =ᵐ[volume] _
      rw [he, Shift.intertwine]
      exact Shift.T_ae _ EventuallyEq.rfl
    intro t ht
    rw [← Complex.ofReal_neg, map_add]
    exact (Lp.coeFn_add ..).trans (((hshift t ht).add (hshift (-t) (by simpa))).trans
      (Eventually.of_forall (even i t _)))

/-! ## Recovery -/

def den (r : ℝ) (ξ : R3) : ℝ := ∑ i, probe i r ξ

theorem probe_pos (r) (ξ) : 0 < probe i r ξ := mul_pos (by norm_num) (Real.cosh_pos _)

theorem q_large (ξ : R3) : ∃ j, angularFrequency ξ ≤ 3 * |q j ξ| := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => q i ξ ^ 2) Finset.univ_nonempty
  have h : angularFrequency ξ ^ 2 ≤ 3 * q j ξ ^ 2 := by
    simpa [Derivative.q_sq] using Finset.univ.sum_le_card_nsmul _ _ hj
  refine ⟨j, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, sq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem den_lower (hr : 0 < r) (ξ : R3) : Real.exp ((r / 6) * angularFrequency ξ) ≤ den r ξ := by
  obtain ⟨j, hj⟩ := q_large ξ
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => probe i r ξ)
    (fun i _ => (probe_pos i r ξ).le) (Finset.mem_univ j))
  rw [probe, ← Real.cosh_abs, Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_of_pos (half_pos hr)]
  linarith [mul_le_mul_of_nonneg_left hj hr.le]

theorem den_pos (hr : 0 < r) (ξ : R3) : 0 < den r ξ :=
  (Real.exp_pos _).trans_le (den_lower hr ξ)

variable {w : Weight}

def ratio (w : Weight) (r : ℝ) (ξ : R3) := w ξ / den r ξ

theorem bounded (hw : w.sigma < 1 ∨ w.rho = 0) (hr : 0 < r) :
    ∃ C, CBound (ratio w r) C := by
  obtain ⟨C, hC, h⟩ := Growth.weight w (show 0 < r / 6 by positivity) le_rfl hw
  refine ⟨C, w.continuous.div (by unfold den probe q; fun_prop)
    (fun ξ => (den_pos hr ξ).ne'), fun ξ => ?_⟩
  rw [ratio, abs_of_pos (div_pos (w.pos _) (den_pos hr _)), div_le_iff₀ (den_pos hr _)]
  specialize h ξ
  rw [Real.rpow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (den_lower hr ξ) hC)

def mulL {m C} (hb : CBound m C) : SpatialL2 E →L[ℂ] SpatialL2 E :=
  { scalarL2 (E := E) m with
    map_smul' := fun c f => by
      change scalarL2 m (c • f) = c • scalarL2 m f
      refine Lp.ext ((hb.ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm))
      filter_upwards [Lp.coeFn_smul c f, hb.ae f] with ξ h e
      rw [h, Pi.smul_apply, Pi.smul_apply, e, smul_comm] }

def sumH : (Fin 3 → SpatialL2 E) →L[ℂ] SpatialL2 E :=
  ∑ i, H.comp (ContinuousLinearMap.proj i)

theorem sum_ae (f : SpatialL2 E) {g : Fin 3 → SpatialL2 E}
    (h : ∀ i, (hartley (g i) : R3 → E) =ᵐ[volume] fun ξ => probe i r ξ • hartley f ξ) :
    (sumH g : R3 → E) =ᵐ[volume] fun ξ => den r ξ • hartley f ξ := by
  rw [sumH, _root_.sum_apply]
  change ((∑ i, hartley (g i) : SpatialL2 E) : R3 → E) =ᵐ[volume] _
  refine (Lp.coeFn_finsetSum ..).trans ?_
  filter_upwards [ae_all_iff.mpr h] with ξ h
  rw [Finset.sum_apply, den, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => h i

/-- Hitting a triple of samples: take Hartleys and sum (`sumH`), multiply by
`weight/den`, and read this as the coefficient vector of a `HartleySpace`. -/
def recovery {C} (hb : CBound (ratio w r) C) :
    (Fin 3 → SpatialL2 E) →L[ℂ] HartleySpace w E :=
  (coeffLIE ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L mulL hb ∘L sumH

theorem recover {C} (hb : CBound (ratio w r) C) (hr : 0 < r)
    (f : SpatialL2 E) (g : Fin 3 → ℂ → SpatialL2 E)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (Metric.ball 0 r))
    (h : ∀ i (t : ℝ), |t| < r →
      (g i t : R3 → E) =ᵐ[volume] fun x => f (x + path i t)) :
    (recovery hb (fun i => sample r (g i))).toL2 = f := by
  let v i := sample r (g i)
  have he : (recovery hb v).hartleyTransform = hartley f := by
    apply Lp.ext
    apply hart_iff_coeff.mpr
    refine (hb.ae (sumH v)).trans ?_
    filter_upwards [sum_ae f (g := v) (fun i => hart_sample i hr f (hg i) (h i))] with ξ he
    rw [he, smul_smul, ratio, div_mul_cancel₀ _ (den_pos hr ξ).ne']
  exact toL2_eq_iff.mpr he

end AnalyticLift

/-- Recover higher regularity from holomorphic extension of translations. -/
theorem lift_translations (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] (w : Weight) (hw : w.sigma < 1 ∨ w.rho = 0) {r : ℝ} (hr : 0 < r) :
    ∃ T : (Fin 3 → SpatialL2 E) →L[ℂ] HartleySpace w E,
      ∀ (f : SpatialL2 E) (g : Fin 3 → ℂ → SpatialL2 E),
        (∀ i, DifferentiableOn ℂ (g i) (Metric.ball 0 r)) →
        (∀ i (t : ℝ), |t| < r →
          (g i t : R3 → E) =ᵐ[volume] fun x => f (x + t • unitVec i)) →
        (T (fun i => g i (Complex.I * (r / 2)) + g i (-Complex.I * (r / 2)))).toL2 = f := by
  obtain ⟨_, hb⟩ := AnalyticLift.bounded hw hr
  exact ⟨_, AnalyticLift.recover hb hr⟩

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
