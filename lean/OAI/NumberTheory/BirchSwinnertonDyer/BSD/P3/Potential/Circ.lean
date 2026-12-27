module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Circle and area averages

A few helpers on rotational invariance and transfer of upper bounds
from circle to area averages.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential

lemma circ_affine (z a : ℂ) :
    MeasurePreserving (fun w ↦ z + a * w) (circ 0 1) (circ z ‖a‖) := by
  have h : Measurable (fun w ↦ z + a * w) := by fun_prop
  refine ⟨h, Measure.ext fun s hs ↦ ?_⟩
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (μ := circ z ‖a‖)]
  congr 1
  have hs' : Measurable (s.indicator (1 : ℂ → ℝ)) := measurable_const.indicator hs
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map_of_stronglyMeasurable h hs'.stronglyMeasurable,
    integral_circ (hs'.fun_comp h), integral_circ hs', circleAverage_def,
    circleAverage_eq_integral_add a.arg]
  have e (θ : ℝ) :
      circleMap z ‖a‖ (θ + a.arg) = z + a * circleMap 0 1 θ := by
    rw [add_comm θ, circleMap_zero, Complex.ofReal_one, one_mul, circleMap,
      Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
  simp_rw [e]

lemma area_rotate (z : ℂ) (R : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun w ↦ z + (w - z) * a) (area z R) (area z R) := by
  have ha' : a ≠ 0 := by simpa using (show ‖a‖ ≠ 0 by rw [ha]; norm_num)
  let F : ℂ →ₗᵢ[ℝ] ℂ := ⟨LinearMap.mulRight ℝ a, fun x ↦ by simp [ha]⟩
  have hF : MeasurePreserving F volume volume := by
    have hf : Function.Surjective F := fun w ↦ ⟨w / a, div_mul_cancel₀ w ha'⟩
    exact (LinearIsometryEquiv.ofSurjective F hf).measurePreserving
  have h : MeasurePreserving (fun w ↦ z + (w - z) * a) volume volume :=
    (measurePreserving_add_left volume z).comp (hF.comp (measurePreserving_sub_right volume z))
  have pre : (fun w ↦ z + (w - z) * a) ⁻¹' closedBall z R = closedBall z R := by
    ext; simp [dist_eq_norm, ha]
  have h' := h.restrict_preimage (measurableSet_closedBall (x := z) (ε := R))
  rw [pre] at h'
  exact h'.smul_measure _

lemma circ_unit : ∀ᵐ w ∂circ 0 1, ‖w‖ = 1 := by
  simpa using ae_circ 0 zero_le_one

lemma lintegral_area_le {z : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0∞} (h : ∀ r, 0 < r → r ≤ R → ∫⁻ w, f w ∂circ z r ≤ C) :
    ∫⁻ w, f w ∂area z R ≤ C := by
  have := isProbabilityMeasure_area z hR
  calc
    _ = ∫⁻ a, ∫⁻ w, f (z + (w - z) * a) ∂area z R ∂circ 0 1 := by
      symm
      refine (lintegral_congr_ae ?_).trans
        (show (∫⁻ _, ∫⁻ w, f w ∂area z R ∂circ 0 1) = _ by simp)
      filter_upwards [circ_unit] with a ha
      exact (area_rotate z R ha).lintegral_comp hf
    _ ≤ ∫⁻ _w, C ∂area z R := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_mono_ae ?_
      have hne : ∀ᵐ w ∂area z R, w ≠ z := by
        rw [ae_area_eq]
        apply ae_restrict_of_ae
        simp [ae_iff]
      filter_upwards [ae_area z R, hne] with w hw hne'
      exact ((circ_affine z (w - z)).lintegral_comp hf).trans_le
        (h _ (norm_pos_iff.mpr <| sub_ne_zero.mpr hne') (by simpa [dist_eq_norm] using hw))
    _ = C := by simp

/-- Deficit of an extended real from an upper bound. -/
def deficit (M : ℝ) (x : EReal) : ℝ≥0∞ := (↑M - x).toENNReal

lemma deficit_coe (M x : ℝ) : deficit M ↑x = ENNReal.ofReal (M - x) := by
  rw [deficit, ← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

lemma deficit_bot (M : ℝ) : deficit M ⊥ = ∞ := by simp [deficit]

lemma deficit_antitone (M : ℝ) : Antitone (deficit M) :=
  fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl h)

lemma sub_deficit {M : ℝ} {x : EReal} (h : x ≤ M) :
    ↑M - (deficit M x : EReal) = x := by
  induction x
  · simp [deficit_bot]
  · rw [deficit_coe, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h)),
      ← EReal.coe_sub, sub_sub_cancel]
  · simp at h

lemma deficit_sub (M : ℝ) (d : ℝ≥0∞) :
    deficit M (↑M - ↑d) = d := by
  by_cases hd : d = ∞
  · simp [hd, deficit_bot]
  rw [← EReal.coe_ennreal_toReal hd, ← EReal.coe_sub, deficit_coe, sub_sub_cancel,
    ENNReal.ofReal_toReal hd]

lemma continuous_coe_sub (M : ℝ) : Continuous (fun x : EReal ↦ ↑M - x) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (EReal.continuousAt_add (p := (↑M, -x))
      (.inl (by simp)) (.inl (by simp))).comp
      (f := fun x ↦ ((M : EReal), -x)) (by fun_prop)

lemma continuous_deficit (M : ℝ) : Continuous (deficit M) :=
  EReal.continuous_toENNReal.comp (continuous_coe_sub M)

variable {μ : Measure ℂ} {f : ℂ → EReal} {x M : ℝ}

lemma LeMean.deficit_le [IsProbabilityMeasure μ] (h : LeMean x f μ)
    (hM : ∀ᵐ z ∂μ, f z ≤ M) :
    ∫⁻ z, deficit M (f z) ∂μ ≤ ENNReal.ofReal (M - x) := by
  have h₁ : ∀ᵐ z ∂μ, (f z).toReal ≤ M := by
    filter_upwards [h.ae, hM] with z hz hzM
    simpa using EReal.toReal_le_toReal hzM hz.2 (EReal.coe_ne_top _)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (M - (f z).toReal) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h.ae] with z hz
      rw [← deficit_coe, EReal.coe_toReal hz.1 hz.2]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub' h.integrable)
        (by filter_upwards [h₁] with z hz; exact sub_nonneg.mpr hz),
        integral_sub (integrable_const M) h.integrable]
      simpa using ENNReal.ofReal_le_ofReal (sub_le_sub_left h.le M)

lemma LeMean.of_sub [IsProbabilityMeasure μ] {d : ℂ → ℝ≥0∞} (hd : AEMeasurable d μ)
    (hf : ∀ᵐ z ∂μ, f z = ↑M - ↑(d z)) (hM : x ≤ M)
    (h : ∫⁻ z, d z ∂μ ≤ ENNReal.ofReal (M - x)) :
    LeMean x f μ := by
  have ht := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hi := integrable_toReal_of_lintegral_ne_top hd ht
  have he : ∀ᵐ z ∂μ, f z = ↑(M - (d z).toReal) := by
    filter_upwards [hf, ae_lt_top' hd ht] with z hz hz'
    rw [hz, EReal.coe_sub, EReal.coe_ennreal_toReal hz'.ne]
  have he' : (fun z ↦ (f z).toReal) =ᵐ[μ] fun z ↦ M - (d z).toReal := by
    filter_upwards [he] with z hz
    rw [hz, EReal.toReal_coe]
  constructor
  · filter_upwards [he] with z hz
    rw [hz]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · exact ((integrable_const M).sub hi).congr he'.symm
  · rw [integral_congr_ae he', integral_sub (integrable_const M) hi,
      integral_toReal hd (ae_lt_top' hd ht), integral_const, probReal_univ, one_smul]
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hM)] at h'
    linarith

lemma LeMean.of_deficit_le [IsProbabilityMeasure μ] (hf : AEMeasurable f μ)
    (hM : ∀ᵐ z ∂μ, f z ≤ M) (hx : x ≤ M)
    (h : ∫⁻ z, deficit M (f z) ∂μ ≤ ENNReal.ofReal (M - x)) :
    LeMean x f μ :=
  LeMean.of_sub ((continuous_deficit M).measurable.comp_aemeasurable hf)
    (by filter_upwards [hM] with z hz; exact (sub_deficit hz).symm) hx h

lemma leMean_area_of_circ {z : ℂ} {R : ℝ} (hR : 0 < R) (hf : Measurable f)
    (hM : ∀ w ∈ closedBall z R, f w ≤ M) (hx : x ≤ M)
    (h : ∀ r, 0 < r → r ≤ R → LeMean x f (circ z r)) :
    LeMean x f (area z R) := by
  have := isProbabilityMeasure_area z hR
  refine LeMean.of_deficit_le hf.aemeasurable ((ae_area z R).mono (fun w ↦ hM w)) hx ?_
  refine lintegral_area_le hR ((continuous_deficit M).measurable.comp hf) ?_
  intro r hr hr'
  refine (h r hr hr').deficit_le ?_
  filter_upwards [ae_circ z hr.le] with w hw using hM w (le_trans hw.le hr')

lemma mem_ap_area {z : ℂ} {s : Set ℂ} :
    s ∈ ap z ↔ Tendsto (fun r ↦ area z r sᶜ) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [mem_ap, area_apply, inter_comm sᶜ]
  rfl

lemma tendsto_ap_of_leMean {z : ℂ} (hf : UpperSemicontinuousAt f z) (hm : Measurable f)
    (ht : f z ≠ ⊤)
    (h : f z ≠ ⊥ → ∀ᶠ r in 𝓝[>] (0 : ℝ), LeMean (f z).toReal f (area z r)) :
    Tendsto f (ap z) (𝓝 (f z)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun a ha ↦ (hf a ha).filter_mono (ap_le_nhds z)⟩
  obtain ⟨a, hba, ha⟩ := EReal.exists_between_coe_real hb
  have hn : f z ≠ ⊥ := (bot_le.trans_lt hb).ne'
  let x := (f z).toReal
  have hx : f z = ↑x := (EReal.coe_toReal ht hn).symm
  have hax : 0 < x - a := sub_pos.mpr (EReal.coe_lt_coe_iff.mp (ha.trans_eq hx))
  rw [Filter.Eventually, mem_ap_area]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hp : 0 < ENNReal.ofReal (x - a) := by positivity
  obtain ⟨δ, _, hδ, hd⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.mul_pos hε.ne' hp.ne')
  let M := x + δ
  have hxM : x < M := lt_add_of_pos_right _ (ENNReal.ofReal_pos.mp hδ)
  obtain ⟨R, hR, hM⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf M (hx.trans_lt (EReal.coe_lt_coe_iff.mpr hxM)))
  filter_upwards [h hn, Ioc_mem_nhdsGT hR] with r hr hr'
  have := isProbabilityMeasure_area z hr'.1
  calc
    _ ≤ area z r {w | ENNReal.ofReal (x - a) ≤ deficit M (f w)} := by
      apply measure_mono
      intro w hw
      refine le_trans ?_ (deficit_antitone M ((le_of_not_gt (show ¬b < f w from hw)).trans hba.le))
      rw [deficit_coe]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := by
      refine (meas_ge_le_lintegral_div
        ((continuous_deficit M).measurable.comp hm).aemeasurable
        hp.ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_of_le_mul ?_)
      refine (hr.deficit_le (M := M) ?_).trans ?_
      · filter_upwards [ae_area z r] with w hw
        exact (hM (closedBall_subset_closedBall hr'.2 hw)).le
      · simpa [M, x] using hd.le

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
