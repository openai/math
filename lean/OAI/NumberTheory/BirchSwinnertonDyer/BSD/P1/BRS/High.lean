module

public import Mathlib.Analysis.MellinTransform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace

/-!
# Analytic toolkit for absolutely convergent Mellin integrals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory

/-- Mellin on (1,∞), with **negative** parameter. -/
def high (f : ℝ → ℂ) (w : ℂ) : ℂ := ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-w-1) * f x

/-- Control on (1,∞) by M times a power. -/
structure Power (f : ℝ → ℂ) (M a : ℝ) : Prop where
  nonneg : 0 ≤ M
  meas : AEStronglyMeasurable f (volume.restrict (Ioi 1))
  bound (x : ℝ) : 1 < x → ‖f x‖ ≤ M * x ^ a

variable {f : ℝ → ℂ} {M a : ℝ} {w : ℂ}

theorem integral_bound {X : ℝ} (hX : 0 < X) (ha : 0 < a)
    (hb : ∀ x, X < x → ‖f x‖ ≤ M * x ^ (-a-1)) :
    ‖∫ x in Ioi X, f x‖ ≤ M / a * X ^ (-a) := by
  have ha' : -a-1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt ha' hX).integrable.const_mul M)
    ((ae_restrict_mem measurableSet_Ioi).mono hb)).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha' hX, sub_add_cancel, neg_div_neg_eq]
  exact le_of_eq (by ring)

namespace Power

private theorem aux (hf : Power f M a) {x c : ℝ} (hx : 1 < x) (hw : c ≤ w.re) :
    ‖(x : ℂ)^(-w-1) * f x‖ ≤ M * x ^ (-(c-a)-1) := by
  have x0 := zero_lt_one.trans hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos x0, sub_re, neg_re, one_re]
  grw [hf.bound x hx]
  rw [mul_left_comm, ← Real.rpow_add x0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) hf.nonneg

theorem bound_high (hf : Power f M a) (hw : a < w.re) :
    ‖high f w‖ ≤ M / (w.re - a) := by
  simpa [high] using integral_bound (X := 1) zero_lt_one (sub_pos.mpr hw)
    (fun _ hx => hf.aux hx (w := w) le_rfl)

private theorem hol (hf : Power f M a) (hw : a < w.re) :
    HolomorphicIntegralAt (volume.restrict (Ioi 1))
      (fun z (x : ℝ) => (x : ℂ)^(-z-1) * f x) w := by
  obtain ⟨c, ha, hc⟩ := exists_between hw
  refine ⟨_, continuous_re.continuousAt (lt_mem_nhds hc), ?_, ?_, _,
    ((integrableOn_Ioi_rpow_of_lt (show -(c-a)-1 < -1 by linarith)
      zero_lt_one).integrable.const_mul M), ?_⟩
  · exact fun _ _ => AEStronglyMeasurable.mul (by apply Measurable.aestronglyMeasurable; fun_prop) hf.meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
    have hx0 : 0 < x := zero_lt_one.trans hx
    simp only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne')]
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    exact hf.aux hx (le_of_lt hz)

theorem analyticAt_high (hf : Power f M a) (hw : a < w.re) :
    AnalyticAt ℂ (high f) w := (hf.hol hw).analyticAt

theorem integrable (hf : Power f M a) (hw : a < w.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^(-w-1) * f x) (Ioi 1) := (hf.hol hw).integrable

theorem has (hf : Power f M a) (hw : a < -w.re) :
    HasMellin ((Ioi 1).indicator f) w (high f (-w)) := by
  simp only [HasMellin, MellinConvergent, mellin, high, smul_eq_mul, neg_neg]
  simp only [← indicator_mul_right _ (fun t : ℝ => (t : ℂ)^(w-1)),
    integrableOn_indicator_iff measurableSet_Ioi, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left zero_le_one, max_eq_right zero_le_one, and_true]
  simpa only [neg_neg] using hf.integrable (w := -w) hw

end Power

namespace Mel

variable {g : ℝ → ℂ} {F G : ℂ}

lemma add (hf : HasMellin f w F) (hg : HasMellin g w G) :
    HasMellin (fun t => f t + g t) w (F + G) := by
  rw [← hf.2, ← hg.2]
  exact hasMellin_add hf.1 hg.1

lemma sub (hf : HasMellin f w F) (hg : HasMellin g w G) :
    HasMellin (fun t => f t - g t) w (F - G) := by
  rw [← hf.2, ← hg.2]
  exact hasMellin_sub hf.1 hg.1

lemma scale (c : ℂ) (hf : HasMellin f w F) :
    HasMellin (fun t => c * f t) w (c * F) := by
  rw [← hf.2]
  exact hasMellin_const_smul hf.1 c

lemma inv (hf : HasMellin f (-w) F) :
    HasMellin (fun t => f t⁻¹) w F := by
  refine ⟨?_, (mellin_comp_inv f w).trans hf.2⟩
  have h := MellinConvergent.comp_rpow (f := f) (s := w) (by norm_num : (-1:ℝ) ≠ 0)
  simp [Real.rpow_neg_one, div_neg] at h
  exact h.mpr hf.1

lemma shift (a : ℂ) (hf : HasMellin f (w + a) F) :
    HasMellin (fun t => (t : ℂ)^a * f t) w F :=
  ⟨MellinConvergent.cpow_smul.mpr hf.1, (mellin_cpow_smul f w a).trans hf.2⟩

lemma change (hf : HasMellin f w F) (he : g =ᵐ[volume.restrict (Ioi 0)] f) (h : G = F) :
    HasMellin g w G := by
  refine ⟨Integrable.congr hf.1 ?_, (integral_congr_ae ?_).trans (hf.2.trans h.symm)⟩
  all_goals filter_upwards [he] with t ht; rw [ht]

end Mel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
