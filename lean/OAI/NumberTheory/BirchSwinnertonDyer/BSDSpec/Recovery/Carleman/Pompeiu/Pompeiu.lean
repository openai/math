module
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cauchy formula for compactly supported C¹ functions

We also need the version multiplied by a meromorphic function with simple poles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Pompeiu

open MeasureTheory Filter Set Metric Complex
open scoped Real Topology

def db (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

variable {f g : ℂ → ℂ}

lemma db_zero {z : ℂ} (h : z ∉ tsupport f) : db f z = 0 := by
  simp [db, fderiv_of_notMem_tsupport ℝ h]

private lemma lc (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w + I * L (I * w) = starRingEnd ℂ w * (L 1 + I * L I) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : ℝ, w = a • (1 : ℂ) + b • I :=
    ⟨w.re, w.im, by simp [real_smul]⟩
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, I_mul_I]
  simp only [map_add, map_smul, map_neg]
  simp only [real_smul, map_mul, conj_ofReal, map_one, conj_I]
  linear_combination (b * L I) * I_sq

private def e (t : ℝ) := exp ((t:ℂ) * I)
private def pt (z : ℂ) (p : ℝ × ℝ) := z + p.1 • e p.2
private def ar (f : ℂ → ℂ) (z : ℂ) (p : ℝ × ℝ) := fderiv ℝ f (pt z p) (e p.2)
private def ag (f : ℂ → ℂ) (z : ℂ) (p : ℝ × ℝ) := fderiv ℝ f (pt z p) (I * e p.2)

private lemma polar (f : ℂ → ℂ) (z : ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • (db f (z + Complex.polarCoord.symm p) / (z - (z + Complex.polarCoord.symm p))) =
      -(ar f z p + I * ag f z p) / 2 := by
  rw [show Complex.polarCoord.symm p = p.1 • e p.2 by
    simp [e, exp_mul_I, real_smul, mul_add]]
  rw [← sub_sub, sub_self, zero_sub, ← pt]
  rw [ar, ag, lc, ← inv_eq_conj (show ‖e p.2‖ = 1 from norm_exp_ofReal_mul_I p.2)]
  rw [real_smul, real_smul, db]
  have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have : e p.2 ≠ 0 := exp_ne_zero _
  field_simp

variable (hf : ContDiff ℝ 1 f)
include hf

private lemma ar_cont (z : ℂ) : Continuous (ar f z) := by
  unfold ar pt e
  have := hf.continuous_fderiv one_ne_zero
  fun_prop

private lemma ag_cont (z : ℂ) : Continuous (ag f z) := by
  unfold ag pt e
  have := hf.continuous_fderiv one_ne_zero
  fun_prop

private lemma radial (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ∫ r in Ioc 0 R, ar f z (r,t) = f (pt z (R,t)) - f z := by
  have hd (r : ℝ) : HasDerivAt (fun s ↦ f (pt z (s,t))) (ar f z (r,t)) r := by
    apply (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul, pt] using ((hasDerivAt_id' r).smul_const (e t)).const_add z
  rw [← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)]
  · simp [pt]
  · exact ((ar_cont hf z).comp (by fun_prop)).intervalIntegrable _ _

private lemma angular (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (-π) π, ag f z (r,t) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s ↦ f (pt z (r,s))) (r • ag f z (r,t)) t := by
    rw [ag, ← map_smul]
    apply (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    dsimp [pt]
    apply HasDerivAt.const_add
    apply HasDerivAt.const_mul
    rw [mul_comm I]
    unfold e
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp
  refine (smul_eq_zero.mp (show r • (∫ t in Ioo (-π) π, ag f z (r,t)) = 0 from ?_)).resolve_left hr.ne'
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)]
  · simp [pt, e]
  · apply Continuous.intervalIntegrable
    have := ag_cont hf z
    fun_prop

private lemma box (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (h : tsupport f ⊆ ball z R) :
    ∫ p in Ioc 0 R ×ˢ Ioo (-π) π,
      -(ar f z p + I * ag f z p) / 2 = π * f z := by
  let μ := (volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π))
  have im {G : ℝ × ℝ → ℂ} (hc : Continuous G) : Integrable G μ := by
    rw [show μ = _ from Measure.prod_restrict _ _]
    apply IntegrableOn.mono_set (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
    exact prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have far (t : ℝ) : f (pt z (R,t)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have := h hz
    simp [mem_ball, dist_eq_norm_sub, pt, e, abs_of_nonneg hR] at this
  rw [integral_div, integral_neg,
    show volume.restrict (Ioc 0 R ×ˢ Ioo (-π) π) = μ from (Measure.prod_restrict _ _).symm,
    integral_add (im (ar_cont hf z)) ((im (ag_cont hf z)).const_mul I), integral_const_mul]
  rw [integral_prod_symm _ (im (ar_cont hf z)), integral_prod _ (im (ag_cont hf z)),
    setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ angular hf z hr.1)]
  simp_rw [radial hf z hR, far]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), integral_zero]
  rw [real_smul]
  push_cast
  ring

variable (hk : HasCompactSupport f)
include hk

lemma cauchy (z : ℂ) :
    ∫ w, db f w / (z - w) = π * f z := by
  obtain ⟨R₀, h⟩ := hk.isCompact.isBounded.subset_ball z
  let R := max 0 R₀
  have hR : tsupport f ⊆ ball z R := h.trans (ball_subset_ball (le_max_right _ _))
  rw [← integral_add_left_eq_self _ z, ← Complex.integral_comp_polarCoord_symm,
    ← box hf z (le_max_left _ _) hR]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
    (show Ioc 0 R ×ˢ Ioo (-π) π ⊆ polarCoord.target from
      prod_mono Ioc_subset_Ioi_self subset_rfl)]
  · exact setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      (fun p hp ↦ polar f z p hp.1.1)
  rintro p ⟨⟨hp, hp'⟩, hnot⟩
  rw [db_zero, zero_div, smul_zero]
  intro hz
  have := mem_ball.mp (hR hz)
  rw [dist_eq_norm_sub, add_sub_cancel_left, norm_polarCoord_symm, abs_of_pos hp] at this
  exact hnot ⟨⟨hp, this.le⟩, hp'⟩

lemma cauchy_int (z : ℂ) :
    Integrable (fun w ↦ db f w / (z - w)) := by
  have h : LocallyIntegrable (fun w : ℂ ↦ w⁻¹) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
    · simp
    · norm_num
    · simp [Real.rpow_neg_one]
    · fun_prop
  have hc : Continuous (fun w ↦ db f (z - w)) := by
    have := hf.continuous_fderiv one_ne_zero
    unfold db; fun_prop
  have he : HasCompactSupport (db f) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    intro w hw
    by_contra hn
    exact hw (db_zero hn)
  simpa [div_eq_mul_inv] using
    (h.integrable_smul_left_of_hasCompactSupport hc
      (he.comp_homeomorph (.subLeft z))).comp_sub_left z

omit hk

lemma smooth_mul (hg : AnalyticOnNhd ℂ g (tsupport f)) :
    ContDiff ℝ 1 (f * g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact hf.contDiffAt.mul (hg z hz).restrictScalars.contDiffAt
  · have : z ∉ tsupport (f * g) := fun h ↦ hz (tsupport_mul_subset_left h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp this)

lemma db_mul (hg : AnalyticOnNhd ℂ g (tsupport f)) (z : ℂ) :
    db (f * g) z = db f z * g z := by
  by_cases hz : z ∈ tsupport f
  · have h := ((hf.differentiable one_ne_zero z).hasFDerivAt.mul
      ((hg z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    simp [db, h]
    linear_combination f z * deriv g z / 2 * I_sq
  · exact (db_zero (fun h ↦ hz (tsupport_mul_subset_left h))).trans
      (by rw [db_zero hz, zero_mul])

omit hf

/-- Cauchy formula with a discrete term v. -/
structure Defect (f : ℂ → ℂ) (z : ℂ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  integrable : Integrable (fun w ↦ db f w * g w / (z - w))
  value : ∫ w, db f w * g w / (z - w) = π * (f z * g z - v)

namespace Defect

variable {g' : ℂ → ℂ} {z v v' : ℂ}

lemma congr (h : Defect f z g v) (hz : g z = g' z)
    (ha : ∀ᵐ w, w ∈ tsupport f → g w = g' w) :
    Defect f z g' v := by
  have e : ∀ᵐ w, db f w * g w / (z - w) = db f w * g' w / (z - w) := by
    filter_upwards [ha] with w hw
    by_cases hm : w ∈ tsupport f
    · rw [hw hm]
    · simp [db_zero hm]
  refine ⟨h.integrable.congr e, ?_⟩
  rw [← integral_congr_ae e, h.value, hz]

lemma add (h : Defect f z g v) (h' : Defect f z g' v') :
    Defect f z (fun w ↦ g w + g' w) (v + v') := by
  constructor <;> simp only [mul_add, add_div]
  · exact h.integrable.add h'.integrable
  · rw [integral_add h.integrable h'.integrable, h.value, h'.value]; ring

lemma zero : Defect f z (fun _ ↦ 0) 0 := by
  constructor <;> simp

include hf hk

lemma analytic (hg : AnalyticOnNhd ℂ g (tsupport f)) :
    Defect f z g 0 := by
  constructor
  · simpa only [db_mul hf hg] using cauchy_int (smooth_mul hf hg) hk.mul_right z
  · simpa only [db_mul hf hg, Pi.mul_apply, sub_zero] using
      cauchy (smooth_mul hf hg) hk.mul_right z

lemma pole {p : ℂ} (hp : z ≠ p) (c : ℂ) :
    Defect f z (fun w ↦ c / (w - p)) (c * (f p / (z - p))) := by
  have avoid (x : ℂ) : ∀ᵐ w, w ≠ x := by simp [ae_iff]
  have e : ∀ᵐ w, db f w * (c / (w - p)) / (z - w) =
      (c / (z - p)) * (db f w / (z - w) - db f w / (p - w)) := by
    filter_upwards [avoid z, avoid p] with w hz hw
    rw [show p - w = -(w - p) by ring]
    have := sub_ne_zero.mpr hp
    have := sub_ne_zero.mpr hw
    have := sub_ne_zero.mpr hz.symm
    field_simp; ring
  constructor
  · exact (((cauchy_int hf hk z).sub (cauchy_int hf hk p)).const_mul (c / (z - p))).congr
      (e.mono (fun _ h ↦ h.symm))
  · rw [integral_congr_ae e, integral_const_mul,
      integral_sub (cauchy_int hf hk z) (cauchy_int hf hk p), cauchy hf hk, cauchy hf hk]
    ring

end Defect
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Pompeiu
