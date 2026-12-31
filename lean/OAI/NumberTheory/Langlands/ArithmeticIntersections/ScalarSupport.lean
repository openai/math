module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGrowth
import Mathlib.Analysis.Analytic.Order
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackedRep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaPulse
import OAI.Analysis.Langlands.LaplaceVerticalStrips

/-!
# Scalar support

Testing the smoothing identity against the tentative spectrum shows that everything
away from the xi zero set is accounted for by ordinary densities. Restriction to that
set thus gives the positive scalar spectrum.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory MeasureTheory Complex Filter Set
open scoped Real SchwartzMap ComplexConjugate
open scoped Topology ContDiff

/-! ### Division away from zeros -/

lemma kernelResponse_off_zero {μ : Measure ℝ} [SFinite μ]
    {r : ℝ → ℝ} {F : ℝ → ℂ} (hz : ∀ x, kernelResponse μ r F x = 0)
    (hd : ContDiff ℝ ∞ F) (hi : Integrable F μ)
    (hr : Integrable (fun t => F t * r t))
    (hnull : ∀ᵐ t, F t ≠ 0) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgi : Integrable g μ) (hgr : Integrable (fun t => g t * r t)) :
    (∫ t in {t | F t ≠ 0}, g t ∂μ) = ∫ t, g t * r t := by
  let b (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨n+1,n+2,by positivity,by linarith⟩
  let N (n : ℕ) t := ‖F t‖^2 + (n+1 : ℝ)⁻¹
  have hN (n : ℕ) : ContDiff ℝ ∞ (N n) := (hd.norm_sq ℝ).add contDiff_const
  have hp n t : 0 < N n t := by unfold N; positivity
  let D n t := b n t * (‖F t‖^2 / N n t)
  have cD n : Continuous (D n) := (b n).continuous.mul
    ((hd.continuous.norm.pow 2).div (hN n).continuous (fun _ => (hp ..).ne'))
  have hD n t : |D n t| ≤ 1 := by
    unfold D
    rw [abs_of_nonneg (mul_nonneg (b n).nonneg (div_nonneg (sq_nonneg _) (hp ..).le))]
    exact (mul_le_of_le_one_right (b n).nonneg
      ((div_le_one (hp ..)).mpr (le_add_of_nonneg_right (by positivity)))).trans (b n).le_one
  have test n : (∫ t, D n t * g t ∂μ) = ∫ t, D n t * (g t * r t) := by
    let ψ (t : ℝ) := (b n t : ℂ) * (conj (F t) / N n t * g t)
    have dψ : ContDiff ℝ ∞ ψ := by
      simp only [ψ, div_eq_mul_inv]
      exact (ofRealCLM.contDiff.comp (b n).contDiff).mul
        (((conjCLE.contDiff.comp hd).mul ((ofRealCLM.contDiff.comp (hN _)).inv
          (fun t => ofReal_ne_zero.mpr (hp n t).ne'))).mul hg)
    have kψ : HasCompactSupport ψ :=
      ((b n).hasCompactSupport.comp_left (g := ofReal) ofReal_zero).mul_right
    obtain ⟨v,hv⟩ := angFTEquiv.surjective (kψ.toSchwartzMap dψ)
    have e t : angFT v t * F t = D n t * g t := by
      have he : angFT v t = ψ t := DFunLike.congr_fun hv t
      rw [he]
      unfold ψ D
      rw [ofReal_mul, ofReal_div, ← normSq_eq_norm_sq, ← mul_conj]
      ring
    have h := kernelResponse_test hi hr v.integrable
    simp_rw [hz, mul_zero, integral_zero, e, mul_assoc] at h
    exact sub_eq_zero.mp h.symm
  let Z := {t | F t ≠ 0}
  have mZ : MeasurableSet Z := (isClosed_eq hd.continuous continuous_const).isOpen_compl.measurableSet
  have lim t (ht : t ∈ Z) : Tendsto (fun n => D n t) atTop (𝓝 1) := by
    have hb : Tendsto (fun n => b n t) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
      exact ((b n).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (le_add_of_le_of_nonneg hn zero_le_one))).symm
    have hn : Tendsto (fun n => N n t) atTop (𝓝 (‖F t‖^2)) := by
      unfold N
      simpa using tendsto_const_nhds (x := ‖F t‖^2) |>.add
        ((tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
    have hne : ‖F t‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ht)
    have ht := hb.mul ((tendsto_const_nhds (x := ‖F t‖^2)).div hn hne)
    rw [one_mul, div_self hne] at ht
    exact ht
  have htend (m : Measure ℝ) (f : ℝ → ℂ) (hf : Integrable f m) :
      Tendsto (fun n => ∫ t, D n t * f t ∂m) atTop (𝓝 (∫ t, Z.indicator f t ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n =>
        ((continuous_ofReal.comp (cD n)).aestronglyMeasurable).mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun t => ?_) hf.norm
      (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hD ..)
    · by_cases hz' : t ∈ Z
      · simpa [Function.comp_def,hz'] using
          (continuous_ofReal.continuousAt.tendsto.comp (lim t hz')).mul_const (f t)
      · have he : F t = 0 := not_not.mp hz'
        simp [D,he,hz']
  have e := tendsto_nhds_unique ((htend μ g hgi).congr test) (htend _ _ hgr)
  rw [integral_indicator mZ] at e
  exact e.trans (integral_congr_ae (hnull.mono fun t ht => indicator_of_mem (show t ∈ Z from ht) _))

@[expose]
def thetaBTest : 𝓢(ℝ, ℂ) where
  toFun x := thetaB x
  smooth' := ofRealCLM.contDiff.comp thetaB_smooth
  decay' k n := by
    obtain ⟨C,hC,h⟩ := thetaB_exp_decay n 1
    refine ⟨C*k.factorial, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ThetaAux.iteratedDeriv_ofReal thetaB_smooth, norm_real, Real.norm_eq_abs]
    have hx := h x
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_comm (|x|^k), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' (by positivity)]
    exact Real.pow_div_factorial_le_exp _ (abs_nonneg _) _

open ThetaCorr

namespace PackedRep

open Langlands

variable {S : Set Nat.Primes} {p u D : ℝ} {μ : Measure ℝ}

lemma theta_response (h : PackedRep S 1 1 p u μ D) (hS : IsSparse S) (hp : 0 < p) (hu : 0 < u)
    (x : ℝ) :
    kernelResponse μ (fun t => quadDensity D t - scalarResidual S t)
      (fun t => angFT thetaBTest t * pulsePower p u t) x = 0 := by
  let f := thetaBTest.compSubConstCLM ℂ x
  have ef y : f y = thetaB (x-y) := by
    change (thetaB (y-x) : ℂ) = _
    rw [← neg_sub x y, thetaB_even]
  let g y := (corrEven S p u y : ℂ)
  have hg t : angFT g (-t) = pulsePower p u t * (scalarResidual S t : ℂ) := by
    rw [mul_comm, ← angFT_pulseCorr, angFT, ofReal_neg, mul_neg]
    exact (corrEven_lap p u hS t).eq
  let K := pulseK S 1 1 p u
  obtain ⟨hi,he⟩ := pulse_smooth p u hS x
  have ei : (fun y => f y * K y) = (fun y => ((thetaB (x-y) * (K y).re : ℝ) : ℂ)) := by
    ext1 y; unfold K; rw [ef,ofReal_mul,pulseK_real]
  have ifK : Integrable (fun y => f y * K y) := ei.symm ▸ hi.ofReal
  have e : (∫ y, f y * K y) = -(∫ y, f y * g y) := by
    rw [ei, integral_complex_ofReal, he, ofReal_neg, ← integral_complex_ofReal]
    simp [ef,g]
  let W t := angFT f t * pulsePower p u t
  have e1 : (∫ t, W t * scalarResidual S t) = 2 * (π : ℝ) * ∫ y, f y * g y := by
    simpa only [hg, W, mul_assoc] using
      integral_angFT_pair (g := g) f.continuous f.integrable (integrable_angFT_schwartz f)
        (corrEven_integrable p u hS).ofReal
  have e2 : (∫ t, W t ∂μ) - (∫ t, W t * quadDensity D t) = -(∫ t, W t * scalarResidual S t) := by
    rw [e1, ← mul_neg, ← e]
    exact h.eq _ ifK
  have iW {r : ℝ → ℝ} (hr : IsPolyDensity r) : Integrable (fun t => W t * r t) := by
    simp only [W, mul_assoc, ← ofReal_mul]
    exact ((pulsePower_poly hp hu).mul hr).integrable_mul (angFTCLM f)
  have eW (t : ℝ) : exp (I*t*x) * (angFT thetaBTest t * pulsePower p u t) = W t := by
    unfold W
    change _ = angFT (fun y => thetaBTest (y-x)) t * _
    rw [angFT_comp_sub_right, ← mul_assoc]
    rfl
  simp only [kernelResponse, freqIntegral, ← mul_assoc (exp _) (_*_ : ℂ), eW, ofReal_sub,
    mul_sub]
  rw [integral_sub (iW (quadDensity_poly D)) (iW (scalarResidual_poly hS))]
  linear_combination e2

lemma theta_zero_discrete : IsDiscrete {t | angFT thetaBTest t = 0} := by
  have ha : AnalyticOnNhd ℝ (angFT thetaBTest) univ := by
    rw [show angFT thetaBTest = fun t : ℝ => xi (1/2 + I*t) from funext fun _ => thetaB_laplace _]
    intro t _
    exact (xi_entire.analyticAt _).restrictScalars.comp
      (analyticAt_const.add (analyticAt_const.mul (ofRealCLM.analyticAt t)))
  have hn : angFT thetaBTest 0 ≠ 0 :=
    (thetaB_zero_iff 0).not.mpr (by simpa using zeta_half_ne_zero)
  simpa using! (mem_codiscrete'.mp (ha.preimage_zero_mem_codiscrete hn)).2

lemma theta_power_smooth (p u : ℝ) :
    ContDiff ℝ ∞ (fun t => angFT thetaBTest t * pulsePower p u t) := by
  have hq := differentiable_laplace_of_compact (by fun_prop) (pulseCorr_hasCompactSupportC p u)
  simp_rw [← angFT_pulseCorr]
  exact ((angFTCLM thetaBTest).smooth _).mul
    ((hq.contDiff.restrict_scalars ℝ).comp (contDiff_const.mul ofRealCLM.contDiff))

lemma scalar (h : PackedRep S 1 1 p u μ D) (hS : IsSparse S) (hp : 0 < p) (hu : 0 < u)
    (h' : RepresentsKernel S 1 1 μ (quadDensity D)) :
    ScalarSpectrum S (μ.restrict {t | angFT thetaBTest t = 0}) := by
  let Z := {t | angFT thetaBTest t = 0}
  have hc : IsClosed Z := isClosed_eq (continuous_angFT _) continuous_const
  have hd : IsDiscrete Z := theta_zero_discrete
  let M := μ.restrict Z
  have hm : M.support ⊆ Z := Measure.support_restrict_subset.trans
    (inter_subset_left.trans_eq hc.closure_eq)
  have hz t (ht : t ∈ M.support) := (thetaB_zero_iff t).mp (hm ht)
  have := h.temperate
  have : IsLocallyFiniteMeasure μ := μ.isLocallyFiniteMeasure_of_hasTemperateGrowth
  have : M.HasTemperateGrowth :=
    Measure.HasTemperateGrowth.mono Measure.restrict_le_self h.temperate
  suffices H : RepresentsKernel S 1 1 M (scalarResidual S) from
    ⟨H, H.growth (scalarResidual_log_bound hS), hz,
      fun h0 => zeta_half_ne_zero (by simpa using hz 0 h0), hd.mono hm⟩
  intro f fd fk
  let r t := quadDensity D t - scalarResidual S t
  let F t := angFT thetaBTest t * pulsePower p u t
  have e : {t | F t ≠ 0} = Zᶜ := by
    ext t; simp [F,Z,(pulsePower_pos hp hu t).ne']
  have hn : ∀ᵐ t, F t ≠ 0 := by
    rw [show (∀ᵐ t, F t ≠ 0) = ({t | F t ≠ 0} ∈ ae volume) by rfl, e]
    exact compl_mem_ae_iff.mpr ((hc.isLindelof.countable_of_isDiscrete hd).measure_zero volume)
  have qr := pulsePower_poly hp hu
  have rr : IsPolyDensity r := (quadDensity_poly D).sub (scalarResidual_poly hS)
  have hi : Integrable F μ := qr.integrable_mul (angFTCLM thetaBTest)
  have hir : Integrable (fun t => F t * r t) := by
    simp only [F,mul_assoc,← ofReal_mul]
    exact (qr.mul rr).integrable_mul (angFTCLM thetaBTest)
  let g := angFTCLM (fk.toSchwartzMap fd)
  have hg : Integrable (angFT f) μ := g.integrable
  have he : (∫ t in Zᶜ, angFT f t ∂μ) = ∫ t, angFT f t * r t := by
    rw [← e]
    exact kernelResponse_off_zero (h.theta_response hS hp hu) (theta_power_smooth ..)
      hi hir hn (g.smooth _) hg (rr.integrable_mul g)
  have e' : (∫ t in Z, angFT f t ∂μ) + ∫ t, angFT f t * r t =
      ∫ t, angFT f t ∂μ :=
    he ▸ integral_add_compl hc.measurableSet hg
  have iq : Integrable (fun t => angFT f t * quadDensity D t) :=
    (quadDensity_poly D).integrable_mul g
  have ir : Integrable (fun t => angFT f t * scalarResidual S t) :=
    (scalarResidual_poly hS).integrable_mul g
  unfold M
  simp only [r, ofReal_sub, mul_sub, integral_sub iq ir] at e'
  rw [← h' f fd fk, ← e']
  abel

end PackedRep
end OAI.NumberTheory.Langlands.ArithmeticIntersections
