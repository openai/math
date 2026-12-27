module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Filter MeasureTheory Set Complex
open scoped Topology

namespace Ray
variable {ι : Type*} [Euler.Base ι] {E : Euler ι}
variable {u : ℂ → ℂ} {n : ℕ}

private lemma decays (he : E.Good (-1/2)) :
    ∃ C : ℝ, ∀ x : ℝ, 6 < x →
      ‖logDeriv E.L x‖ ≤ C * Real.exp (-(Real.log 2) / 2 * x) := by
  obtain ⟨d, hd⟩ := he.degree_bdd
  use d * Euler.bound ι 2 0
  intro x hx
  have re (z : ℂ) (hz : dist z x ≤ 1) : x - 1 ≤ z.re := by
    have := le_trans (re_le_norm ((x:ℂ)-z)) (show ‖(x:ℂ)-z‖ ≤ 1 by rwa [← dist_eq_norm_sub, dist_comm])
    rw [sub_re, ofReal_re] at this
    linarith
  rw [he.logDeriv_L (by rw [ofReal_re]; linarith), ← div_one (_ * _)]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
  · refine he.analyticOnNhd_logL.differentiableOn.diffContOnCl_ball ?_
    intro z hz
    change _ < z.re
    linarith [re z hz]
  · intro z hz
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine he.norm_logL_le_exp hd (by norm_num) ?_ (by linarith) (by linarith [re z hz.le])
    exact fun v => .inr (Real.log_le_log (by norm_num) (Euler.two_le_q v))

private lemma unitFTC (hu : ∀ x : ℝ, 0 ≤ x → AnalyticAt ℂ u x ∧ u x ≠ 0)
    (x : ℝ) (hx : 0 ≤ x) :
    u x / ‖u x‖ * exp (-I * ofReal (∫ t in (0:ℝ)..x, (logDeriv u t).im)) =
      u 0 / ‖u 0‖ := by
  let g := fun t : ℝ => logDeriv u t
  let f := fun y : ℝ => -(∫ t in (0:ℝ)..y, g t)
  have ag (y : ℝ) (hy : 0 ≤ y) : AnalyticAt ℝ g y :=
    (((hu y hy).1.deriv.div (hu y hy).1 (hu y hy).2).restrictScalars
      ).comp (ofRealCLM.analyticAt y)
  have ig (y : ℝ) (hy : 0 ≤ y) : IntervalIntegrable g volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    exact fun z hz => (ag z hz.1).continuousAt.continuousWithinAt
  have df (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f (-g y) y := by
    refine (intervalIntegral.integral_hasDerivAt_right (ig y hy) ?_ (ag y hy).continuousAt).neg
    exact ContinuousOn.stronglyMeasurableAtFilter (isOpen_analyticAt ℝ g)
      (fun _ h => h.continuousAt.continuousWithinAt) y (ag y hy)
  have d (y : ℝ) (hy : y ∈ uIcc 0 x) :
      HasDerivAt (fun y : ℝ => u y * exp (f y)) 0 y := by
    rw [uIcc_of_le hx] at hy
    obtain ⟨hu, nz⟩ := hu y hy.1
    convert hu.differentiableAt.hasDerivAt.comp_ofReal.mul (df y hy.1).cexp using 1
    dsimp [g, logDeriv]
    field_simp
    ring
  have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) d
    intervalIntegrable_const).symm
  simp [f] at h
  change u x * exp (f x) - u 0 = 0 at h
  have e : -I * ofReal (∫ t in (0:ℝ)..x, (logDeriv u t).im) = f x - (f x).re := by
    change -I * ofReal (∫ t in (0:ℝ)..x, imCLM (g t)) = _
    rw [imCLM.intervalIntegral_comp_comm (ig x hx)]
    apply Complex.ext <;> simp [f]
  rw [e, exp_sub, ← ofReal_exp, ← norm_exp, div_mul_div_comm, ← ofReal_mul, ← norm_mul,
    sub_eq_zero.mp h]

theorem phase (he : E.Good (-1/2))
    (hu : ∀ z : ℂ, 0 < z.re ∨ z = 0 → AnalyticAt ℂ u z ∧ u z ≠ 0)
    (hf : ∀ z : ℂ, 1/2 < z.re → E.L z = z^n * u z) :
    let f := fun z : ℂ => z^n * u z
    let g := fun x : ℝ => (logDeriv f x).im
    IntegrableOn g (Ioi 0) ∧
      u 0 / ‖u 0‖ = exp (-I * ofReal (∫ x in Ioi 0, g x)) := by
  intro f g
  let h := fun x : ℝ => (logDeriv u x).im
  have Hu (x : ℝ) (hx : 0 ≤ x) := hu x (by simpa using hx.lt_or_eq')
  have gh : EqOn g h (Ioi 0) := by
    intro x hx
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    obtain ⟨hd,hz⟩ := Hu x (le_of_lt hx)
    have := logDeriv_zpow (x : ℂ) (n : ℤ)
    simp only [zpow_natCast, Int.cast_natCast] at this
    unfold g f
    rw [logDeriv_fun_mul (f := fun z : ℂ => z^n) x
       (pow_ne_zero _ hx') hz (by fun_prop) hd.differentiableAt, this]
    simp [div_im, h]
  have ch : ContinuousOn h (Ici 0) := by
    intro x hx
    obtain ⟨hd,hz⟩ := Hu x hx
    apply ContinuousAt.continuousWithinAt
    exact continuous_im.continuousAt.comp
      ((hd.deriv.div hd hz).continuousAt.comp continuous_ofReal.continuousAt)
  have ih : IntegrableOn h (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 6 by norm_num)]
    apply IntegrableOn.union
    · exact ((ch.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    obtain ⟨C, hb⟩ := decays he
    have hneg : -(Real.log 2) / 2 < 0 := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
    refine ((integrableOn_exp_mul_Ioi hneg 6).const_mul C).mono'
      ((ch.mono ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 6 < x at hx
      have hx' : 1/2 < (x : ℂ).re := by rw [ofReal_re]; linarith
      have eq : E.L =ᶠ[𝓝 (x : ℂ)] f :=
        (continuous_re.continuousAt.eventually (lt_mem_nhds hx')).mono hf
      rw [← gh (show x ∈ Ioi 0 from lt_trans (by norm_num) hx)]
      apply le_trans (abs_im_le_norm _)
      have : logDeriv E.L x = logDeriv f x := by
        simp only [logDeriv, Pi.div_apply, eq.deriv_eq, eq.self_of_nhds]
      exact this ▸ hb _ hx
  refine ⟨ih.congr_fun gh.symm measurableSet_Ioi, ?_⟩
  have lu : Tendsto (fun x : ℝ => u x / ‖u x‖) atTop (𝓝 1) := by
    have := he.tendsto_L_real.div
      (he.tendsto_L_real.norm.ofReal) (by simp)
    rw [norm_one, ofReal_one, div_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop (1/2)] with x hx
    have hx0 : 0 < x := by linarith
    simp only [Pi.div_apply]
    rw [hf x hx, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx0.le,
      ofReal_mul, ofReal_pow, mul_div_mul_left _ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hx0.ne'))]
  rw [setIntegral_congr_fun measurableSet_Ioi gh]
  have hm := (intervalIntegral_tendsto_integral_Ioi _ ih tendsto_id).ofReal
  have ht := lu.mul (hm.const_mul (-I)).cexp
  rw [one_mul] at ht
  symm
  refine tendsto_nhds_unique (ht.congr' ?_) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 0] with x hx using unitFTC Hu x hx

end Ray

open CategoryTheory
open scoped TensorProduct

theorem artin_phase {K : Type} [Field K] [NumberField K] [Places K]
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T) (i : F →ₐ[K] AlgebraicClosure K)
    (u : ℂ → ℂ) (hu : ∀ z : ℂ, 0 < z.re ∨ z = 0 → AnalyticAt ℂ u z ∧ u z ≠ 0) :
    let L := (A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom)).L
    let f := fun z : ℂ => z ^ A.twistMultiplicity e τ * u z
    let g := fun x : ℝ => (logDeriv f x).im
    (∀ z : ℂ, 1/2 < z.re → L z = f z) →
    IntegrableOn g (Ioi 0) ∧
    u 0 / ‖u 0‖ = exp (-I * ofReal (∫ x in Ioi 0, g x)) :=
  Ray.phase (A.twistEuler_good he (openKer_pull_quotient τ i)) hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
