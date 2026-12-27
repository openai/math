module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Circ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Summing subharmonic families

If every term is subharmonic and the pointwise sum of positive parts
is locally bounded, the absolute sum is controlled in mean at any
center where it is finite; there is an extended sum, subharmonic, whose
singular locus is exactly where the absolute sum diverges. We also sum
the Riesz measures.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
open Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter MeasureTheory
open scoped ENNReal Topology

open Real Set Metric
namespace Scalar

variable {ι : Type*} (u : ι → ℂ → EReal)

def total (z : ℂ) : ℝ≥0∞ := ∑' i, (u i z).abs
def pos (z : ℂ) : ℝ≥0∞ := ∑' i, (u i z).toENNReal
def value (z : ℂ) : ℝ := ∑' i, (u i z).toReal

open Classical in
def extended (z : ℂ) : EReal := if total u z < ∞ then value u z else ⊥

variable {u} {z : ℂ} {μ : Measure ℂ}

lemma extended_ne_top : extended u z ≠ ⊤ := by unfold extended; split <;> simp

lemma extended_ne_bot : extended u z ≠ ⊥ ↔ total u z < ∞ := by
  unfold extended
  split <;> simp [*]

lemma finite_each (h : total u z < ∞) (i : ι) :
    u i z ≠ ⊤ ∧ u i z ≠ ⊥ := by
  have hi := ENNReal.lt_top_of_tsum_ne_top h.ne i
  constructor <;> intro e <;> simp [e] at hi

lemma summable (h : total u z < ∞) : Summable (fun i ↦ (u i z).toReal) := by
  apply Summable.of_norm
  exact tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_top_of_le_ne_top h.ne (ENNReal.tsum_le_tsum fun _ ↦ enorm_toReal_le _))

lemma value_le : ‖value u z‖ₑ ≤ total u z :=
  enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ ↦ enorm_toReal_le _)

section

variable [Countable ι]

lemma measurable_total (h : ∀ i, Measurable (u i)) : Measurable (total u) :=
  Measurable.tsum fun i ↦ continuous_eabs.measurable.comp (h i)

lemma measurable_pos (h : ∀ i, Measurable (u i)) : Measurable (pos u) :=
  Measurable.tsum fun i ↦ EReal.continuous_toENNReal.measurable.comp (h i)

lemma measurable_value (h : ∀ i, Measurable (u i)) : Measurable (value u) :=
  Measurable.tsum fun i ↦ (h i).ereal_toReal

lemma integrable_value (hm : ∀ i, Measurable (u i)) (h : (∫⁻ w, total u w ∂μ) < ∞) :
    Integrable (value u) μ :=
  ⟨(measurable_value hm).aestronglyMeasurable,
    (lintegral_mono fun _ ↦ value_le).trans_lt h⟩

lemma swap (hm : ∀ i, Measurable (u i))
    (ht : ∀ᵐ w ∂μ, total u w < ∞)
    {g : ℂ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun w ↦ (total u w).toReal * g w) μ) :
    HasSum (fun i ↦ ∫ w, (u i w).toReal * g w ∂μ) (∫ w, value u w * g w ∂μ) := by
  refine hasSum_integral_of_dominated_convergence
    (fun i w ↦ (u i w).abs.toReal * |g w|)
    (fun i ↦ ((hm i).ereal_toReal.mul hg).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro i
    filter_upwards [ht] with w hw
    rw [← enorm_toReal_eq (finite_each hw i).1 (finite_each hw i).2]
    exact le_of_eq (norm_mul _ _)
  · filter_upwards [ht] with w hw
    exact (ENNReal.summable_toReal hw.ne).mul_right _
  · apply hi.abs.congr
    filter_upwards [ht] with w hw
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, tsum_mul_right,
      total, ENNReal.tsum_toReal_eq (fun i ↦ (ENNReal.lt_top_of_tsum_ne_top hw.ne i).ne)]
  · filter_upwards [ht] with w hw
    exact (summable hw).hasSum.mul_right _

end

lemma lintegral_lower {f : ℂ → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ z, f z ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

lemma pos_lower {f : ℂ → EReal} {x : ℝ} (h : LeMean x f μ) :
    ENNReal.ofReal (∫ w, (f w).toReal ∂μ) ≤ ∫⁻ w, (f w).toENNReal ∂μ := by
  refine (lintegral_lower h.integrable).trans (lintegral_mono_ae ?_)
  filter_upwards [h.ae] with w hw
  rw [EReal.toENNReal_of_ne_top hw.1]

lemma lintegral_abs_le {f : ℂ → EReal} {x : ℝ} (h : LeMean x f μ) :
    (∫⁻ w, (f w).abs ∂μ) ≤ ENNReal.ofReal (-x) + 2 * ∫⁻ w, (f w).toENNReal ∂μ := by
  calc
    _ = ∫⁻ w, ENNReal.ofReal |(f w).toReal| ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [h.ae] with w hw
        rw [← EReal.abs_def, EReal.coe_toReal hw.1 hw.2]
    _ ≤ ENNReal.ofReal (-x + ∫ w, (|(f w).toReal| + (f w).toReal) ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal h.integrable.abs
          (ae_of_all _ fun _ ↦ abs_nonneg _), integral_add h.integrable.abs h.integrable]
        exact ENNReal.ofReal_le_ofReal (by linarith [h.le])
    _ ≤ _ := by
        refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl
          ((lintegral_lower (h.integrable.abs.add h.integrable)).trans ?_))
        rw [← lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ∞)]
        apply lintegral_mono_ae
        filter_upwards [h.ae] with w hw
        rw [Pi.add_apply, EReal.toENNReal_of_ne_top hw.1]
        rcases le_total 0 (f w).toReal with e|e
        · rw [abs_of_nonneg e, two_mul, ENNReal.ofReal_add e e]
        · rw [abs_of_nonpos e, neg_add_cancel, ENNReal.ofReal_zero]
          exact bot_le

lemma ofReal_neg_le_abs (x : EReal) :
    ENNReal.ofReal (-x.toReal) ≤ x.abs :=
  (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans (by
    rw [← Real.norm_eq_abs, ofReal_norm]; exact enorm_toReal_le _)

variable [Countable ι]

lemma lintegral_pos (hm : ∀ i, AEMeasurable (u i) μ) :
    ∫⁻ w, pos u w ∂μ = ∑' i, ∫⁻ w, (u i w).toENNReal ∂μ :=
  lintegral_tsum fun i ↦ EReal.continuous_toENNReal.measurable.comp_aemeasurable (hm i)

lemma total_bound (hm : ∀ i, AEMeasurable (u i) μ)
    (h : ∀ i, u i z ≠ ⊥ → LeMean (u i z).toReal (u i) μ) :
    (∫⁻ w, total u w ∂μ) ≤ total u z + 2 * ∫⁻ w, pos u w ∂μ := by
  unfold total
  erw [lintegral_tsum (fun i ↦ continuous_eabs.measurable.comp_aemeasurable (hm i)),
    lintegral_pos hm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  by_cases e : u i z = ⊥
  · simp [e]
  exact (lintegral_abs_le (h i e)).trans (add_le_add (ofReal_neg_le_abs _) le_rfl)

lemma extended_leMean (hm : ∀ i, Measurable (u i))
    (hz : extended u z ≠ ⊥)
    (hp : (∫⁻ w, pos u w ∂μ) < ∞)
    (h : ∀ i, u i z ≠ ⊥ → LeMean (u i z).toReal (u i) μ) :
    LeMean (extended u z).toReal (extended u) μ := by
  have hz' := extended_ne_bot.mp hz
  have hi : (∫⁻ w, total u w ∂μ) < ∞ :=
    (total_bound (fun i ↦ (hm i).aemeasurable) h).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hz', ENNReal.mul_lt_top (by simp) hp⟩)
  have ht := ae_lt_top (measurable_total hm) hi.ne
  have e : (fun w ↦ (extended u w).toReal) =ᵐ[μ] value u := by
    filter_upwards [ht] with w hw
    rw [extended, _root_.ite_eq_left hw, EReal.toReal_coe]
  refine ⟨ht.mono (fun _ hw ↦ ⟨extended_ne_top, extended_ne_bot.mpr hw⟩),
    (integrable_value hm hi).congr e.symm, ?_⟩
  rw [integral_congr_ae e, extended, _root_.ite_eq_left hz', EReal.toReal_coe]
  have hs : HasSum (fun i ↦ ∫ w, (u i w).toReal ∂μ) (∫ w, value u w ∂μ) := by
    simpa using swap hm ht (measurable_const (a := 1))
      ((integrable_toReal_of_lintegral_ne_top (measurable_total hm).aemeasurable hi.ne).mul_const 1)
  exact hasSum_le (fun i ↦ (h i (finite_each hz' i).2).le) (summable hz').hasSum hs

variable {r : ℝ}

lemma disk_eq (z : ℂ) (hr : 0 < r) (f : ℂ → ℝ≥0∞) :
    volume (closedBall z r) * (∫⁻ w, f w ∂area z r) = ∫⁻ w in closedBall z r, f w := by
  rw [area, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (measure_closedBall_pos volume z hr).ne'
      measure_closedBall_lt_top.ne, one_mul]

lemma prob_bound [IsProbabilityMeasure μ] {f : ℂ → ℝ≥0∞} {A : ℝ≥0∞}
    (h : ∀ᵐ w ∂μ, f w ≤ A) : ∫⁻ w, f w ∂μ ≤ A := by
  simpa using lintegral_mono_ae (g := fun _ ↦ A) h

lemma total_disk_bound (hu : ∀ i, Subharmonic (u i)) (hr : 0 < r)
    {A : ℝ≥0∞} (hA : ∀ w ∈ closedBall z r, pos u w ≤ A) :
    (∫⁻ w in closedBall z r, total u w) ≤
      volume (closedBall z r) * (total u z + 2*A) := by
  have := isProbabilityMeasure_area z hr
  rw [← disk_eq _ hr]
  apply mul_le_mul_right
  refine (total_bound (fun i ↦ (hu i).measurable.aemeasurable)
    (fun i h ↦ (hu i).leMean_area h hr)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_right (prob_bound ((ae_area z r).mono hA)) _)

@[no_expose] def cutoffC : ℝ := bound_mass_closedBall.choose

lemma cutoffC_pos : 0 < cutoffC := bound_mass_closedBall.choose_spec.1

lemma cutoff (hu : ∀ i, Subharmonic (u i)) (h : ∃ z, total u z < ∞) (z : ℂ) (hr : 0 < r) :
    (∑' i, riesz (u i) (closedBall z r)) ≤ ENNReal.ofReal (cutoffC / r^2) *
      ∫⁻ w in closedBall z (2*r), total u w := by
  have hm i : Measurable fun w ↦ (u i w).abs :=
    continuous_eabs.measurable.comp (hu i).measurable
  unfold total
  rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  have hi := h.imp fun _ hz ↦ (finite_each hz i).2
  rw [← ofReal_measureReal ((hu i).riesz_closedBall_lt_top hi z r).ne]
  refine (ENNReal.ofReal_le_ofReal (bound_mass_closedBall.choose_spec.2
    ((hu i).hasCurvature hi) z r hr (subset_univ _))).trans ?_
  have hc : 0 ≤ cutoffC / r^2 := by have := cutoffC_pos; positivity
  change ENNReal.ofReal (cutoffC / r^2 * _) ≤ _
  rw [ENNReal.ofReal_mul hc]
  refine mul_le_mul_right ((lintegral_lower (((hu i).locallyIntegrable hi).integrableOn_isCompact
    (isCompact_closedBall _ _)).abs).trans (lintegral_mono fun w ↦ ?_)) _
  rw [← Real.norm_eq_abs, ofReal_norm]
  exact enorm_toReal_le _

structure Good (u : ι → ℂ → EReal) : Prop where
  sub : ∀ i, Subharmonic (u i)
  bound : ∀ z : ℂ, ∀ r : ℝ, ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ w ∈ closedBall z r, pos u w ≤ A

namespace Good

variable (hu : Good u)
include hu

omit [Countable ι] in
lemma pos_circle (z : ℂ) (hr : 0 < r) :
    (∫⁻ w, pos u w ∂circ z r) < ∞ := by
  obtain ⟨A, hA, hb⟩ := hu.bound z r
  exact lt_of_le_of_lt (prob_bound ((ae_circ z hr.le).mono (fun w hw ↦
    hb w (sphere_subset_closedBall hw)))) hA

lemma total_integral (h : ∃ z, total u z < ∞) {K : Set ℂ} (hK : IsCompact K) :
    (∫⁻ w in K, total u w) < ∞ := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨r, hr, h⟩ := hK.isBounded.subset_closedBall_lt 0 z
  obtain ⟨A, hA, hb⟩ := hu.bound z r
  exact ((lintegral_mono_set h).trans (total_disk_bound hu.sub hr hb)).trans_lt
    (ENNReal.mul_lt_top measure_closedBall_lt_top (ENNReal.add_lt_top.mpr
      ⟨hz, ENNReal.mul_lt_top (by simp) hA⟩))

lemma locally_total (h : ∃ z, total u z < ∞) :
    LocallyIntegrable (fun w ↦ (total u w).toReal) :=
  locallyIntegrable_iff.mpr fun _ hK ↦ integrable_toReal_of_lintegral_ne_top
    (measurable_total (fun i ↦ (hu.sub i).measurable)).aemeasurable
    (hu.total_integral h hK).ne

lemma finite_mass (h : ∃ z, total u z < ∞) {K : Set ℂ} (hK : IsCompact K) :
    Measure.sum (fun i ↦ riesz (u i)) K < ∞ := by
  obtain ⟨r, hr, he⟩ := hK.isBounded.subset_closedBall_lt 0 0
  refine (measure_mono he).trans_lt ?_
  rw [Measure.sum_apply _ measurableSet_closedBall]
  exact (cutoff hu.sub h 0 hr).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.total_integral h (isCompact_closedBall ..)))

omit hu in
private lemma budget (hs : ∀ i, Subharmonic (u i))
    (h : (∫⁻ w in closedBall z (r+1), pos u w) < ∞) :
    ∃ a : ι → ℝ≥0∞, (∑' i, a i) < ∞ ∧
      ∀ w ∈ closedBall z r, ∀ i, (u i w).toENNReal ≤ a i := by
  let a i := (volume (closedBall z 1))⁻¹ *
    ∫⁻ w in closedBall z (r+1), (u i w).toENNReal
  refine ⟨a, ?_, fun w hw i ↦ ?_⟩
  · unfold a
    rw [ENNReal.tsum_mul_left, ← lintegral_pos (fun i ↦ (hs i).measurable.aemeasurable)]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (measure_closedBall_pos _ _ zero_lt_one)) h
  by_cases e : u i w = ⊥
  · simp [e]
  have h := (hs i).leMean_area e zero_lt_one
  have sub : closedBall w 1 ⊆ closedBall z (r+1) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hw])
  rw [EReal.toENNReal_of_ne_top ((hs i).ne_top _)]
  refine ((ENNReal.ofReal_le_ofReal h.le).trans (pos_lower h)).trans ?_
  unfold a
  have ev : volume (closedBall w 1) = volume (closedBall z 1) := by
    rw [Measure.addHaar_closedBall _ _ zero_le_one, Measure.addHaar_closedBall _ _ zero_le_one]
  rw [area, lintegral_smul_measure, ev, smul_eq_mul]
  exact mul_le_mul_right (lintegral_mono_set sub) _

omit hu in
lemma of_area (hs : ∀ i, Subharmonic (u i))
    (hi : ∀ K, IsCompact K → (∫⁻ w in K, total u w) < ∞) :
    Good u ∧ ∃ z, total u z < ∞ := by
  have hp (w) : pos u w ≤ total u w := ENNReal.tsum_le_tsum fun i ↦ by
    rw [abs_eq_add]
    exact le_self_add
  refine ⟨⟨hs, fun z r ↦ ?_⟩, ?_⟩
  · obtain ⟨a,ha,h⟩ := budget (z := z) (r := r) hs
      ((lintegral_mono hp).trans_lt (hi _ (isCompact_closedBall ..)))
    exact ⟨_, ha, fun w hw ↦ ENNReal.tsum_le_tsum (h w hw)⟩
  · have : NeZero (volume.restrict (closedBall (0:ℂ) 1)) :=
      ⟨Measure.restrict_eq_zero.not.mpr (measure_closedBall_pos _ _ zero_lt_one).ne'⟩
    exact (ae_lt_top (measurable_total fun i ↦ (hs i).measurable)
      (hi _ (isCompact_closedBall 0 1)).ne).exists

/-- Uniform summable upper bounds on a neighborhood. -/
lemma local_upper (z : ℂ) :
    ∃ M : ι → ℝ, Summable M ∧ ∀ᶠ w in 𝓝 z, ∀ i, u i w ≤ M i := by
  obtain ⟨A, hA, hb⟩ := hu.bound z (1+1)
  have hi : (∫⁻ w in closedBall z (1+1), pos u w) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ A)
      ((ae_restrict_mem measurableSet_closedBall).mono hb)) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hA measure_closedBall_lt_top
  obtain ⟨a,ha,h⟩ := budget hu.sub hi
  refine ⟨_, ENNReal.summable_toReal ha.ne, ?_⟩
  filter_upwards [closedBall_mem_nhds z zero_lt_one] with w hw i
  rw [EReal.coe_ennreal_toReal (ENNReal.lt_top_of_tsum_ne_top ha.ne i).ne]
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h w hw i))
  rw [EReal.coe_toENNReal_eq_max]
  exact le_max_right ..

omit hu [Countable ι] in
private lemma deficit_eq {M : ι → ℝ} (hM : Summable M) (hb : ∀ i, u i z ≤ M i) :
    extended u z =
      ↑(∑' i, M i) - (↑(∑' i, deficit (M i) (u i z)) : EReal) := by
  by_cases h : total u z < ∞
  · have he (i : ι) := EReal.coe_toReal (finite_each h i).1 (finite_each h i).2
    have hp (i : ι) : 0 ≤ M i - (u i z).toReal :=
      sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ((he i).le.trans (hb i)))
    have hd (i : ι) : deficit (M i) (u i z) = ENNReal.ofReal (M i - (u i z).toReal) := by
      rw [← deficit_coe, he]
    simp_rw [hd]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp (hM.sub (summable h)), EReal.coe_ennreal_ofReal,
      max_eq_left (tsum_nonneg hp), ← EReal.coe_sub, hM.tsum_sub (summable h),
      sub_sub_cancel, extended, _root_.ite_eq_left h]
    rfl
  have hd : ∑' i, deficit (M i) (u i z) = ∞ := by
    by_contra hd
    have he (i : ι) : u i z = ↑(M i - (deficit (M i) (u i z)).toReal) := by
      rw [EReal.coe_sub, EReal.coe_ennreal_toReal (ENNReal.lt_top_of_tsum_ne_top hd i).ne,
        sub_deficit (hb i)]
    apply h
    have hs := tsum_enorm_ne_top_iff_summable_norm.mpr
      (hM.sub (ENNReal.summable_toReal hd)).norm
    refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr hs)
    refine tsum_congr fun i ↦ ?_
    conv_lhs => rw [he i]
    rw [EReal.abs_def, ← Real.norm_eq_abs, ofReal_norm]
  simp [hd, extended, h]

lemma usc : UpperSemicontinuous (extended u) := by
  intro z
  obtain ⟨M, hM, hb⟩ := hu.local_upper z
  have hs : LowerSemicontinuous (fun w ↦ ∑' i, deficit (M i) (u i w)) :=
    lowerSemicontinuous_tsum fun i ↦
      (continuous_deficit _).comp_upperSemicontinuous_antitone (hu.sub i).usc (deficit_antitone _)
  have hc : Continuous (fun d : ℝ≥0∞ ↦ (d : EReal)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ EReal.tendsto_coe_ennreal.mpr tendsto_id
  have he : UpperSemicontinuous (fun w ↦
      ↑(∑' i, M i) - (↑(∑' i, deficit (M i) (u i w)) : EReal)) :=
    ((continuous_coe_sub _).comp hc).comp_lowerSemicontinuous_antitone hs
      fun _ _ h ↦ EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  intro a ha
  rw [deficit_eq hM (mem_of_mem_nhds hb)] at ha
  filter_upwards [hb, he z _ ha] with w hw e
  rwa [deficit_eq hM hw]

lemma subharmonic : Subharmonic (extended u) where
  ne_top _ := extended_ne_top
  usc := hu.usc
  leMean_circ {z} hz _ hr := extended_leMean (fun i ↦ (hu.sub i).measurable) hz
    (hu.pos_circle z hr) (fun i h ↦ (hu.sub i).leMean_circ h hr)

lemma ae (h : ∃ z, total u z < ∞) : ∀ᵐ z ∂volume, total u z < ∞ := by
  simp_rw [← extended_ne_bot] at h ⊢
  exact hu.subharmonic.ae_ne_bot h

open Laplacian in
lemma curvature (h : ∃ z, total u z < ∞) :
    HasCurvature (value u) (.ofMeasure (Measure.sum fun i ↦ riesz (u i))) := by
  have hm i := (hu.sub i).measurable
  have hf := Mass.FiniteOn.ofMeasure (s := univ) fun _ hK _ ↦ hu.finite_mass h hK
  refine ⟨isOpen_univ, locallyIntegrableOn_univ.mpr (locallyIntegrable_iff.mpr fun _ hK ↦
    integrable_value hm (hu.total_integral h hK)), hf, ?_⟩
  intro φ hφ hc hs
  have hi := hf.integrable hφ.continuous hc hs
  rw [Mass.total_ofMeasure] at hi
  have hw := swap hm (hu.ae h) (continuous_laplacian (hφ.of_le (by decide))).measurable
    (integrable_test (locallyIntegrableOn_univ.mpr (hu.locally_total h)) hφ hc hs)
  rw [← hw.tsum_eq, Mass.integral_ofMeasure, integral_sum_measure hi, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hn := h.imp fun _ hz ↦ (finite_each hz i).2
  rw [((hu.sub i).hasCurvature hn).test φ hφ hc hs, Mass.integral_ofMeasure]

/-- The partial sums converge everywhere (possibly to minus infinity). -/
lemma hasSum (z : ℂ) : HasSum (fun i ↦ u i z) (extended u z) := by
  classical
  obtain ⟨M,hM,h⟩ := hu.local_upper z
  let g i := deficit (M i) (u i z)
  have hb := mem_of_mem_nhds h
  have he (s : Finset ι) :
      ∑ i ∈ s, u i z = ↑(∑ i ∈ s, M i) + -(↑(∑ i ∈ s, g i) : EReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi e =>
      simp only [Finset.sum_insert hi, EReal.coe_add, EReal.coe_ennreal_add]
      rw [e, ← sub_deficit (hb i), EReal.neg_add (by simp) (by simp)]
      exact add_add_add_comm (↑(M i) : EReal) _ _ _
  rw [deficit_eq hM hb]
  unfold HasSum
  simp_rw [he]
  exact (EReal.continuousAt_add (p := (↑(∑' i, M i), -(↑(∑' i, g i) : EReal)))
    (by simp) (by simp)).tendsto.comp
      ((EReal.tendsto_coe.mpr hM.hasSum).prodMk_nhds
        (EReal.tendsto_coe_ennreal.mpr ENNReal.summable.hasSum).neg)

end Good

lemma volume_cb (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) = ENNReal.ofReal (r^2 * π) := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

omit [Countable ι] in
private lemma disk_upper {p : Growth} (hp : ∀ w : ℂ, pos u w ≤ ENNReal.ofReal (p ‖w‖))
    (z : ℂ) (r : ℝ) (w) (hw : w ∈ closedBall z r) :
    pos u w ≤ ENNReal.ofReal (p (r+‖z‖)) :=
  (hp w).trans (ENNReal.ofReal_le_ofReal (p.mono (by
    simpa using (dist_triangle w z 0).trans (add_le_add (mem_closedBall.mp hw) le_rfl))))

omit [Countable ι] in
lemma good_of_growth (hs : ∀ i, Subharmonic (u i))
    {p : Growth} (hp : ∀ w : ℂ, pos u w ≤ ENNReal.ofReal (p ‖w‖)) : Good u :=
  ⟨hs, fun z r => ⟨_, ENNReal.ofReal_lt_top, disk_upper hp z r⟩⟩

lemma integral_growth (hs : ∀ i, Subharmonic (u i))
    {p : Growth} (hp : ∀ w : ℂ, pos u w ≤ ENNReal.ofReal (p ‖w‖))
    (h : ∃ z, total u z < ∞) :
    ∃ q : Growth, ∀ r, 0 ≤ r →
      (∫⁻ w in closedBall 0 r, total u w) ≤ ENNReal.ofReal (q r) := by
  obtain ⟨z,hz⟩ := h
  let R := Growth.const ‖z‖
  let S := Growth.id + R + 1
  refine ⟨(S^2 * Growth.const π) *
    (Growth.const (total u z).toReal + 2 * p.comp (S + R)), fun r hr => ?_⟩
  have hs' : S r = r + ‖z‖ + 1 := by simp [S,R,max_eq_right hr]
  have hr' : 0 < S r := by rw [hs']; positivity
  have sub : closedBall 0 r ⊆ closedBall z (S r) :=
    closedBall_subset_closedBall' (by rw [dist_zero_left,hs']; linarith)
  refine (lintegral_mono_set sub).trans
    ((total_disk_bound hs hr' (disk_upper hp z _)).trans ?_)
  rw [volume_cb _ hr'.le]
  simp only [Growth.mul_apply, Growth.pow_apply, Growth.const_apply, abs_of_pos pi_pos,
    Growth.add_apply, abs_of_nonneg ENNReal.toReal_nonneg, Growth.two_apply,
    Growth.comp_apply, R, abs_norm]
  conv_rhs =>
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hz.ne, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]

lemma mass_growth (hs : ∀ i, Subharmonic (u i))
    {p : Growth} (hp : ∀ w : ℂ, pos u w ≤ ENNReal.ofReal (p ‖w‖))
    (h : ∃ z, total u z < ∞) :
    ∃ q : Growth, ∀ r, 0 ≤ r →
      (∑' i, riesz (u i) (closedBall 0 r)) ≤ ENNReal.ofReal (q r) := by
  obtain ⟨p,hp⟩ := integral_growth hs hp h
  refine ⟨Growth.const cutoffC * p.comp (2 * (Growth.id + 1)), fun r hr ↦ ?_⟩
  refine (ENNReal.tsum_le_tsum fun i ↦ measure_mono (μ := riesz (u i))
    (closedBall_subset_closedBall (lt_add_one r).le)).trans
      ((cutoff hs h 0 (by positivity)).trans ?_)
  simp only [Growth.mul_apply, Growth.const_apply, abs_of_pos cutoffC_pos,
    Growth.comp_apply, Growth.two_apply, Growth.add_apply, Growth.one_apply,
    Growth.id_apply, max_eq_right hr, ENNReal.ofReal_mul cutoffC_pos.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (div_le_self cutoffC_pos.le (by nlinarith))) (hp _ (by positivity))

omit [Countable ι] in
lemma Good.restrict (hu : Good u) (p : ι → Prop) :
    Good (fun i : Subtype p ↦ u i) :=
  ⟨fun i ↦ hu.sub i, fun z r ↦ by
    obtain ⟨A,hA,h⟩ := hu.bound z r
    exact ⟨A,hA,fun w hw ↦
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (h w hw)⟩⟩

omit [Countable ι] in
lemma total_restrict_le (p : ι → Prop) (z : ℂ) :
    total (fun i : Subtype p ↦ u i) z ≤ total u z :=
  ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := p)) (fun i => (u i z).abs)

end Scalar
end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
