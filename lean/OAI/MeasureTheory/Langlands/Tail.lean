module

public import OAI.Probability.Langlands.ProbabilityDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tail continuity facts for finite real measures
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.MeasureTheory.Langlands


lemma tendsto_measureReal_of_mem_iff {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {L : Filter ι} [L.IsCountablyGenerated] {s : ι → Set α} {t : Set α}
    (hs : ∀ i, MeasurableSet (s i)) (ht : MeasurableSet t)
    (h : ∀ᵐ a ∂μ, ∀ᶠ i in L, a ∈ s i ↔ a ∈ t) :
    Tendsto (fun i ↦ μ.real (s i)) L (𝓝 (μ.real t)) := by
  have aux : Tendsto (fun i ↦ ∫ a, (s i).indicator (fun _ ↦ (1 : ℝ)) a ∂μ) L
      (𝓝 (∫ a, t.indicator (fun _ ↦ (1 : ℝ)) a ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    · exact Eventually.of_forall fun i ↦
        (measurable_const.indicator (hs i)).aestronglyMeasurable
    · exact Eventually.of_forall fun i ↦ Eventually.of_forall fun a ↦ by
        by_cases ha : a ∈ s i <;> simp [ha]
    · exact integrable_const _
    · filter_upwards [h] with a ha
      apply tendsto_const_nhds.congr'
      filter_upwards [ha] with i hi
      by_cases hm : a ∈ s i
      · rw [indicator_of_mem hm, indicator_of_mem (hi.mp hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (mt hi.mpr hm)]
  simpa only [integral_indicator_const _ (hs _), integral_indicator_const _ ht,
    smul_eq_mul, mul_one] using aux

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma tendsto_real_Ioi_right (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Ioi y)) (𝓝[>] x) (𝓝 (μ.real (Ioi x))) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ioi)
    measurableSet_Ioi (.of_forall fun z ↦ ?_)
  rcases lt_or_ge x z with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y (hy : y < z)
    simp only [mem_Ioi]
    exact iff_of_true hy h
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    have h' := h.trans_lt hy
    exact iff_of_false h'.not_gt h.not_gt

lemma tendsto_real_Ici_right (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Ici y)) (𝓝[>] x) (𝓝 (μ.real (Ioi x))) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ici)
    measurableSet_Ioi (.of_forall fun z ↦ ?_)
  rcases lt_or_ge x z with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y (hy : y < z)
    simp only [mem_Ici, mem_Ioi]
    exact iff_of_true hy.le h
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    have h' := h.trans_lt hy
    exact iff_of_false h'.not_ge h.not_gt

lemma tendsto_real_Ioi_left (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Ioi y)) (𝓝[<] x) (𝓝 (μ.real (Ici x))) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ioi)
    measurableSet_Ici (.of_forall fun z ↦ ?_)
  rcases lt_or_ge z x with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y (hy : z < y)
    simp only [mem_Ioi, mem_Ici]
    exact iff_of_false hy.not_gt h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    have h' := hy.trans_le h
    exact iff_of_true h' h

lemma tendsto_real_Ici_left (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Ici y)) (𝓝[<] x) (𝓝 (μ.real (Ici x))) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ici)
    measurableSet_Ici (.of_forall fun z ↦ ?_)
  rcases lt_or_ge z x with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y (hy : z < y)
    simp only [mem_Ici]
    exact iff_of_false hy.not_ge h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    have h' := hy.trans_le h
    exact iff_of_true h'.le h

lemma antitone_real_Ioi : Antitone fun y ↦ μ.real (Ioi y) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

lemma tendsto_real_Ioi_atTop :
    Tendsto (fun y ↦ μ.real (Ioi y)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := μ)]
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ioi)
    .empty (.of_forall fun z ↦ ?_)
  filter_upwards [eventually_gt_atTop z] with y hy
  exact iff_of_false hy.not_gt (notMem_empty z)

lemma tendsto_real_Ioi_atBot :
    Tendsto (fun y ↦ μ.real (Ioi y)) atBot (𝓝 (μ.real univ)) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ioi)
    .univ (.of_forall fun z ↦ ?_)
  filter_upwards [eventually_lt_atBot z] with y hy
  exact iff_of_true hy (mem_univ _)

lemma real_Iic (x : ℝ) : μ.real (Iic x) = μ.real univ - μ.real (Ioi x) := by
  rw [← measureReal_compl measurableSet_Ioi, compl_Ioi]

lemma antitone_real_Ici : Antitone fun y ↦ μ.real (Ici y) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

lemma tendsto_real_Ici_atTop :
    Tendsto (fun y ↦ μ.real (Ici y)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := μ)]
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ici)
    .empty (.of_forall fun z ↦ ?_)
  filter_upwards [eventually_gt_atTop z] with y hy
  exact iff_of_false hy.not_ge (notMem_empty z)

lemma tendsto_real_Ici_atBot :
    Tendsto (fun y ↦ μ.real (Ici y)) atBot (𝓝 (μ.real univ)) := by
  refine tendsto_measureReal_of_mem_iff μ (fun _ ↦ measurableSet_Ici)
    .univ (.of_forall fun z ↦ ?_)
  filter_upwards [eventually_lt_atBot z] with y hy
  exact iff_of_true hy.le (mem_univ _)

lemma real_Iio (x : ℝ) : μ.real (Iio x) = μ.real univ - μ.real (Ici x) := by
  rw [← measureReal_compl measurableSet_Ici, compl_Ici]

lemma monotone_real_Iic : Monotone fun y ↦ μ.real (Iic y) :=
  fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)

lemma tendsto_real_Iic_left (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Iic y)) (𝓝[<] x) (𝓝 (μ.real (Iio x))) := by
  simp only [real_Iic, real_Iio]
  exact (tendsto_real_Ioi_left μ x).const_sub (μ.real univ)

lemma tendsto_real_Iic_right (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Iic y)) (𝓝[>] x) (𝓝 (μ.real (Iic x))) := by
  simp only [real_Iic]
  exact (tendsto_real_Ioi_right μ x).const_sub (μ.real univ)

lemma tendsto_real_Iic_atTop :
    Tendsto (fun y ↦ μ.real (Iic y)) atTop (𝓝 (μ.real univ)) := by
  simp only [real_Iic]
  simpa using (tendsto_real_Ioi_atTop μ).const_sub (μ.real univ)

lemma tendsto_real_Iic_atBot :
    Tendsto (fun y ↦ μ.real (Iic y)) atBot (𝓝 0) := by
  simp only [real_Iic]
  simpa using (tendsto_real_Ioi_atBot μ).const_sub (μ.real univ)

lemma monotone_real_Iio : Monotone fun y ↦ μ.real (Iio y) :=
  fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)

lemma tendsto_real_Iio_left (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Iio y)) (𝓝[<] x) (𝓝 (μ.real (Iio x))) := by
  simp only [real_Iio]
  exact (tendsto_real_Ici_left μ x).const_sub (μ.real univ)

lemma tendsto_real_Iio_right (x : ℝ) :
    Tendsto (fun y ↦ μ.real (Iio y)) (𝓝[>] x) (𝓝 (μ.real (Iic x))) := by
  simp only [real_Iio, real_Iic]
  exact (tendsto_real_Ici_right μ x).const_sub (μ.real univ)

lemma tendsto_real_Iio_atTop :
    Tendsto (fun y ↦ μ.real (Iio y)) atTop (𝓝 (μ.real univ)) := by
  simp only [real_Iio]
  simpa using (tendsto_real_Ici_atTop μ).const_sub (μ.real univ)

lemma tendsto_real_Iio_atBot :
    Tendsto (fun y ↦ μ.real (Iio y)) atBot (𝓝 0) := by
  simp only [real_Iio]
  simpa using (tendsto_real_Ici_atBot μ).const_sub (μ.real univ)

variable {μ} {ν : Measure ℝ} [IsFiniteMeasure ν]

lemma forall_real_Ici_le_iff_Ioi :
    (∀ x, μ.real (Ici x) ≤ ν.real (Ici x)) ↔ ∀ x, μ.real (Ioi x) ≤ ν.real (Ioi x) :=
  ⟨fun h x ↦ le_of_tendsto_of_tendsto' (tendsto_real_Ici_right μ x)
    (tendsto_real_Ici_right ν x) h, fun h x ↦ le_of_tendsto_of_tendsto'
    (tendsto_real_Ioi_left μ x) (tendsto_real_Ioi_left ν x) h⟩

lemma measure_ext_of_real_Ici (h : ∀ x, μ.real (Ici x) = ν.real (Ici x)) : μ = ν :=
  Measure.ext_of_Ici μ ν fun x ↦ by
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal (h x)

lemma measure_ext_of_real_Iic (h : ∀ x, μ.real (Iic x) = ν.real (Iic x)) : μ = ν :=
  Measure.ext_of_Iic μ ν fun x ↦ by
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal (h x)

lemma measure_ext_of_real_Ioi (h : ∀ x, μ.real (Ioi x) = ν.real (Ioi x)) : μ = ν :=
  measure_ext_of_real_Ici fun x ↦ tendsto_nhds_unique_of_eventuallyEq
    (tendsto_real_Ioi_left μ x) (tendsto_real_Ioi_left ν x) (.of_forall h)

end OAI.MeasureTheory.Langlands
