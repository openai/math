module

public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import OAI.NumberTheory.Langlands.UnitDecay
public import OAI.Analysis.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.MeasureExt

/-!
# Pure point nature of frequency measures
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FrequencyBound

open Analysis.Langlands

variable {Z : Measure ℝ} (hz : FrequencyBound Z)
include hz

lemma hasTemperateGrowth : Z.HasTemperateGrowth :=
  hz.growth.hasTemperateGrowth_log

lemma finite_inter_support {K : Set ℝ} (hK : IsCompact K) : (K ∩ Z.support).Finite := by
  have := hz.growth.isLocallyFiniteMeasure
  by_contra hi
  let e := Set.Infinite.natEmbedding _ hi
  apply (hK.measure_lt_top (μ := Z)).not_ge
  calc
    ⊤ = ∑' _ : ℕ, (1 : ENNReal) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' n, Z {(e n).val} := ENNReal.tsum_le_tsum fun n ↦ hz.lower _ (e n).property.2
    _ = Z (⋃ n, {(e n).val}) :=
      (measure_iUnion (fun i j hij ↦ disjoint_singleton.2 <|
        Subtype.val_injective.ne (e.injective.ne hij)) (fun _ ↦ measurableSet_singleton _)).symm
    _ ≤ Z K := measure_mono (iUnion_subset fun n ↦ singleton_subset_iff.mpr (e n).property.1)

lemma support_countable : Z.support.Countable :=
  (countable_iUnion fun n : ℕ ↦
    (hz.finite_inter_support (isCompact_closedBall (0 : ℝ) n)).countable).mono (by
      rw [← iUnion_inter, Metric.iUnion_closedBall_nat, univ_inter])

lemma support_discrete : IsDiscrete Z.support := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  refine ⟨Metric.ball t 1 \ ((Metric.closedBall t 1 ∩ Z.support) \ {t}),
    Metric.isOpen_ball.sdiff ((hz.finite_inter_support (isCompact_closedBall t 1)).sdiff).isClosed,
    subset_antisymm ?_ (singleton_subset_iff.mpr
      ⟨⟨Metric.mem_ball_self one_pos, fun h ↦ h.2 rfl⟩, ht⟩)⟩
  exact fun x hx ↦ by_contra fun h ↦
    hx.1.2 ⟨⟨Metric.ball_subset_closedBall hx.1.1, hx.2⟩, h⟩

lemma hasSum_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f Z) :
    HasSum (fun t ↦ Z.real {t} • f t) (∫ t, f t ∂Z) := by
  have hs : Function.support (fun t ↦ Z.real {t} • f t) ⊆ Z.support := by
    intro t ht
    by_contra hn
    have : Z {t} = 0 := measure_mono_null (singleton_subset_iff.mpr
      (show t ∈ Z.supportᶜ from hn)) Measure.measure_compl_support
    simp [Function.mem_support, measureReal_def, this] at ht
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  have : Countable Z.support := countable_coe_iff.mpr hz.support_countable
  have h := hasSum_integral_iUnion (s := fun t : Z.support ↦ {t.val})
    (fun _ ↦ measurableSet_singleton _)
    (fun _ _ h ↦ disjoint_singleton.2 (Subtype.val_injective.ne h)) hf.integrableOn
  have e : (⋃ t : Z.support, {t.val}) = Z.support := by simp
  simpa only [Function.comp_def, integral_singleton, e,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr Measure.measure_compl_support)] using h

lemma integral_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f Z) :
    ∫ t, f t ∂Z = ∑' t, Z.real {t} • f t :=
  (hz.hasSum_integral hf).tsum_eq.symm

lemma integrable_angFT {f : ℝ → ℂ} (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (angFT f) Z :=
  haveI := hz.hasTemperateGrowth
  integrable_angFT_of_hasCompactSupport hd hc

lemma summable_weight : Summable (fun t ↦ Z.real {t} / (1 + |t|)^2) := by
  have h := hz.growth.integrable_neg_rpow_log (by norm_num : (1:ℝ) < 2)
  simpa [Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + |(_ : ℝ)|), div_eq_mul_inv]
    using (hz.hasSum_integral h).summable

lemma isLocallyFiniteMeasure : IsLocallyFiniteMeasure Z :=
  hz.growth.isLocallyFiniteMeasure

lemma measure_singleton_ne_top (t : ℝ) : Z {t} ≠ ⊤ :=
  haveI := hz.isLocallyFiniteMeasure
  isCompact_singleton.measure_lt_top.ne

lemma mem_support_iff {t : ℝ} : t ∈ Z.support ↔ Z {t} ≠ 0 := by
  refine ⟨fun h ↦ (zero_lt_one.trans_le (hz.lower t h)).ne', ?_⟩
  contrapose!
  exact fun hn ↦ measure_mono_null (singleton_subset_iff.mpr hn) Measure.measure_compl_support

lemma eq_sum_support :
    Z = Measure.sum fun t : Z.support ↦ Z {t.val} • Measure.dirac t.val := by
  have : Countable Z.support := hz.support_countable.to_subtype
  simp_rw [← Measure.restrict_singleton]
  rw [← Measure.restrict_iUnion, show (⋃ t : Z.support, {t.val}) = Z.support by simp,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr Measure.measure_compl_support)]
  · exact fun _ _ h ↦ disjoint_singleton.2 (Subtype.val_injective.ne h)
  · exact fun _ ↦ measurableSet_singleton _

lemma eq_sum : Z = Measure.sum fun t ↦ Z {t} • Measure.dirac t := by
  refine hz.eq_sum_support.trans (Measure.ext fun s hs ↦ ?_)
  rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  refine tsum_subtype_eq_of_support_subset (f := fun t ↦ (Z {t} • Measure.dirac t) s)
    (s := Z.support) ?_
  intro t ht
  exact hz.mem_support_iff.mpr (fun h ↦ ht (by simp [h]))

lemma summable_inv_sq :
    Summable (fun t : Z.support ↦ (1 + t.val^2)⁻¹) := by
  refine ((hz.summable_weight.subtype _).mul_left 2).of_nonneg_of_le
    (fun _ ↦ by positivity) ?_
  rintro ⟨t,ht⟩
  have h1 : 1 ≤ Z.real {t} := by
    simpa [measureReal_def] using ENNReal.toReal_mono
      (hz.measure_singleton_ne_top t) (hz.lower t ht)
  change (1+t^2)⁻¹ ≤ 2 * (Z.real {t} / (1+|t|)^2)
  field_simp
  exact le_trans (show (1+|t|)^2 ≤ (1+t^2)*2*1 by
    nlinarith [sq_abs t, sq_nonneg (1-|t|)]) (by gcongr)

end OAI.NumberTheory.Langlands.FrequencyBound
