module

public import OAI.NumberTheory.BSD.C04.Down.Core
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# Age measure

Measure lemmas for down sets. Every lower set has null frontier; in particular, **no**
measurability assumptions are needed, and rectangle approximations exist.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace OAI.NumberTheory.BSD.C04

variable {ι : Type} {h : ℝ} {a : ι → ℝ}

/-! ## Measure normalization -/

lemma axisMeasure_prob (hh : 0 < h) : IsProbabilityMeasure (axisMeasure h) := by
  constructor
  rw [axisMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
    smul_eq_mul, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
  rw [inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one]

lemma axisMeasure_real_Iio (h t : ℝ) :
    (axisMeasure h).real (Iio t) = max (min t h) 0 / h := by
  rw [Measure.real_def, axisMeasure, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iio, smul_eq_mul, Iio_inter_Ioo, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 h with hh|hh
  · rw [max_eq_left (inv_nonneg.mpr hh), div_eq_inv_mul]
  · rw [max_eq_right (le_trans (min_le_right t h) hh), mul_zero, zero_div]

lemma axisMeasure_ae : ∀ᵐ x ∂axisMeasure h, x ∈ Ioo 0 h := by
  rw [ae_iff, axisMeasure, Measure.smul_apply, ae_iff.mp (ae_restrict_mem measurableSet_Ioo),
    smul_zero]

variable [Fintype ι]

lemma isOpen_ageBox : IsOpen (ageBox h a) :=
  isOpen_Ioo.prod <| isOpen_set_pi (toFinite _) fun _ _ ↦ isOpen_Ioo

lemma ageMeasure_prob (hh : 0 < h) (ha : ∀ i, 0 < a i) :
    IsProbabilityMeasure (ageMeasure h a) := by
  have := axisMeasure_prob hh
  have := fun i ↦ axisMeasure_prob (ha i)
  rw [ageMeasure]
  infer_instance

lemma pi_axisMeasure_eq (a : ι → ℝ) :
    Measure.pi (fun i ↦ axisMeasure (a i)) = (∏ i, ENNReal.ofReal (a i)⁻¹) •
      volume.restrict (univ.pi fun i ↦ Ioo 0 (a i)) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [Measure.smul_apply, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  simp only [axisMeasure, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma pi_axisMeasure_absolutelyContinuous (a : ι → ℝ) :
    Measure.pi (fun i ↦ axisMeasure (a i)) ≪ volume := by
  rw [pi_axisMeasure_eq]
  exact Measure.absolutelyContinuous_restrict.smul_left _

lemma ageMeasure_eq (h : ℝ) (a : ι → ℝ) :
    ageMeasure h a = (ENNReal.ofReal h⁻¹ * ∏ i, ENNReal.ofReal (a i)⁻¹) •
      volume.restrict (ageBox h a) := by
  rw [ageMeasure]
  nth_rw 1 [axisMeasure]
  rw [Measure.prod_smul_left, pi_axisMeasure_eq, Measure.prod_smul_right, smul_smul,
    Measure.prod_restrict]
  rfl

lemma ageMeasure_absolutelyContinuous (h : ℝ) (a : ι → ℝ) :
    ageMeasure h a ≪ volume := by
  rw [ageMeasure_eq]
  exact Measure.absolutelyContinuous_restrict.smul_left _

lemma ageMeasure_ae (h : ℝ) (a : ι → ℝ) :
    ∀ᵐ x ∂ageMeasure h a, x ∈ ageBox h a := by
  rw [ae_iff, ageMeasure_eq, Measure.smul_apply,
    ae_iff.mp (ae_restrict_mem isOpen_ageBox.measurableSet), smul_zero]

/-! ## Single-space identification -/

namespace Age

section
omit [Fintype ι]

/-- Combine the coordinates with `none` indexing the `u` coordinate. -/
def asPi : Age ι ≃ₜ (Option ι → ℝ) where
  toEquiv := (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℝ)).symm
  continuous_toFun := continuous_pi fun i ↦ by
    cases i with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd
  continuous_invFun :=
    (continuous_apply none).prodMk <| continuous_pi fun i ↦ continuous_apply (some i)

@[simp] lemma asPi_none (x : Age ι) : asPi x none = x.1 := rfl
@[simp] lemma asPi_some (x : Age ι) (i : ι) : asPi x (some i) = x.2 i := rfl
@[simp] lemma asPi_symm (x : Option ι → ℝ) :
    asPi.symm x = (x none, fun i ↦ x (some i)) := rfl

end

lemma measurePreserving_asPi (μ : Option ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving asPi ((μ none).prod <| Measure.pi fun i ↦ μ (some i)) (Measure.pi μ) := by
  refine ⟨asPi.measurable, Eq.symm <| Measure.pi_eq fun s hs ↦ ?_⟩
  have : asPi ⁻¹' univ.pi s = s none ×ˢ univ.pi (fun i ↦ s (some i)) := by
    ext
    simp [Set.mem_pi, Option.forall]
  rw [Measure.map_apply asPi.measurable (.univ_pi hs), this, Measure.prod_prod, Measure.pi_pi,
    Fintype.prod_option]

lemma volume_preserving_asPi : MeasurePreserving (asPi (ι := ι)) volume volume :=
  measurePreserving_asPi fun _ ↦ volume

end Age

/-! ## Null frontiers -/

lemma volume_null_frontier {s : Set (Age ι)} (hs : IsLowerSet s) :
    volume (frontier s) = 0 := by
  have h : IsLowerSet (Age.asPi.symm ⁻¹' s) := fun _ _ e ↦ hs ⟨e _, fun _ ↦ e _⟩
  have hmp : MeasurePreserving (Age.asPi (ι := ι)).symm volume volume :=
    MeasurePreserving.symm Age.asPi.toMeasurableEquiv Age.volume_preserving_asPi
  rw [← hmp.measure_preimage (isClosed_frontier.measurableSet.nullMeasurableSet),
    Homeomorph.preimage_frontier]
  exact h.null_frontier

lemma age_null_frontier {s : Set (Age ι)} (hs : IsLowerSet s) :
    ageMeasure h a (frontier s) = 0 :=
  ageMeasure_absolutelyContinuous h a (volume_null_frontier hs)

lemma age_lower_nullMeasurableSet (s : LowerSet (Age ι)) :
    NullMeasurableSet (s : Set (Age ι)) (ageMeasure h a) :=
  nullMeasurableSet_of_null_frontier (age_null_frontier s.lower)

lemma age_ae_mem_interior (s : LowerSet (Age ι)) :
    ∀ᵐ x ∂ageMeasure h a, x ∈ s → x ∈ interior (s : Set (Age ι)) := by
  refine ae_iff.mpr (measure_mono_null ?_ (age_null_frontier s.lower))
  intro x hx
  change ¬ (_ → _) at hx
  obtain ⟨hm, hi⟩ := Classical.not_imp.mp hx
  exact ⟨subset_closure hm, hi⟩

lemma age_aemeasurable_of_antitone {f : Age ι → ℝ} (hf : Antitone f) :
    AEMeasurable f (ageMeasure h a) := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace _ (ageMeasure h a)) ℝ _ _ f
  refine measurable_of_Ioi fun t ↦ ?_
  exact age_lower_nullMeasurableSet (h := h) (a := a)
    ⟨f ⁻¹' Ioi t, fun _ _ e m ↦ lt_of_lt_of_le m (hf e)⟩

lemma age_integrable_of_antitone {f : Age ι → ℝ} (hf : Antitone f) :
    Integrable f (ageMeasure h a) := by
  refine (integrable_const (max (f 0) (-f (h,a)))).mono'
    (age_aemeasurable_of_antitone hf).aestronglyMeasurable ?_
  filter_upwards [ageMeasure_ae h a] with x hx
  rw [mem_ageBox] at hx
  rw [Real.norm_eq_abs, abs_eq_max_neg]
  exact max_le_max (hf ⟨hx.1.1.le, fun i ↦ (hx.2 i).1.le⟩)
    (neg_le_neg (hf ⟨hx.1.2.le, fun i ↦ (hx.2 i).2.le⟩))

/-! ## Prefixes and rectangles -/

namespace Age
section
omit [Fintype ι]

/-- Strict prefix rectangle with given upper corner. -/
def rect (z : Age ι) : LowerSet (Age ι) :=
  uPrefix z.1 ⊓ ⨅ i, yPrefix i (z.2 i)

@[simp] lemma mem_rect {x z : Age ι} :
    x ∈ rect z ↔ x.1 < z.1 ∧ ∀ i, x.2 i < z.2 i := by
  simp [rect]

lemma coe_rect (z : Age ι) :
    (rect z : Set (Age ι)) = Iio z.1 ×ˢ (univ.pi fun i ↦ Iio (z.2 i)) := by
  ext
  simp

lemma rect_le {s : LowerSet (Age ι)} {z : Age ι} (hz : z ∈ s) : rect z ≤ s :=
  fun _ hx ↦ s.lower ⟨(mem_rect.mp hx).1.le, fun i ↦ ((mem_rect.mp hx).2 i).le⟩ hz

lemma rect_mono : Monotone (rect (ι := ι)) := fun _ _ e _ hx ↦
  mem_rect.mpr ⟨(mem_rect.mp hx).1.trans_le e.1, fun i ↦ ((mem_rect.mp hx).2 i).trans_le (e.2 i)⟩

end

lemma real_rect (h : ℝ) (a : ι → ℝ) (z : Age ι) :
    (ageMeasure h a).real (rect z) =
      max (min z.1 h) 0 / h * ∏ i, (max (min (z.2 i) (a i)) 0 / a i) := by
  rw [coe_rect, Measure.real_def, ageMeasure, Measure.prod_prod, ENNReal.toReal_mul, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp only [← Measure.real_def, axisMeasure_real_Iio]

lemma measurePreserving_u (ha : ∀ i, 0 < a i) :
    MeasurePreserving Prod.fst (ageMeasure h a) (axisMeasure h) := by
  have := fun i ↦ axisMeasure_prob (ha i)
  exact measurePreserving_fst

lemma measurePreserving_y (hh : 0 < h) (ha : ∀ i, 0 < a i) (i : ι) :
    MeasurePreserving (fun x ↦ x.2 i) (ageMeasure h a) (axisMeasure (a i)) := by
  have := axisMeasure_prob hh
  have := fun j ↦ axisMeasure_prob (ha j)
  exact (measurePreserving_eval (fun j ↦ axisMeasure (a j)) i).comp measurePreserving_snd

lemma real_uPrefix (ha : ∀ i, 0 < a i) (s : ℝ) :
    (ageMeasure h a).real (uPrefix (ι := ι) s) = max (min s h) 0 / h := by
  change (ageMeasure h a).real (Prod.fst ⁻¹' Iio s) = _
  rw [Measure.real_def, (measurePreserving_u ha).measure_preimage
    measurableSet_Iio.nullMeasurableSet, ← Measure.real_def, axisMeasure_real_Iio]

lemma real_yPrefix (hh : 0 < h) (ha : ∀ i, 0 < a i) (i : ι) (s : ℝ) :
    (ageMeasure h a).real (yPrefix i s) = max (min s (a i)) 0 / a i := by
  change (ageMeasure h a).real ((fun x ↦ x.2 i) ⁻¹' Iio s) = _
  rw [Measure.real_def, (measurePreserving_y hh ha i).measure_preimage
    measurableSet_Iio.nullMeasurableSet, ← Measure.real_def, axisMeasure_real_Iio]

/-! ## Approximation by rectangles -/

open Classical in
/-- Increasing finite sets of corners exhausting a lower set in the age box. -/
def corners (h : ℝ) (a : ι → ℝ) (s : LowerSet (Age ι)) (n : ℕ) : Finset (Age ι) :=
  ((Finset.range n).image (TopologicalSpace.denseSeq _)).filter fun x ↦
    x ∈ ageBox h a ∧ x ∈ s

lemma corners_mono {s : LowerSet (Age ι)} : Monotone (corners h a s) := by
  classical
  exact fun _ _ e ↦ Finset.filter_subset_filter _ <|
    Finset.image_subset_image (Finset.range_mono e)

lemma corners_spec {s : LowerSet (Age ι)} {n : ℕ} {z : Age ι} (hz : z ∈ corners h a s n) :
    z ∈ ageBox h a ∧ z ∈ s := by
  classical
  exact (Finset.mem_filter.mp hz).2

omit [Fintype ι] in
lemma exists_strict_mono_mem {t : Set (Age ι)} (ht : IsOpen t) {x : Age ι} (hx : x ∈ t) :
    ∃ y ∈ t, x.1 < y.1 ∧ ∀ i, x.2 i < y.2 i := by
  have hT : Tendsto (fun r : ℝ ↦ (x.1 + r, fun i ↦ x.2 i + r)) (𝓝[>] 0) (𝓝 x) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have hC : Continuous (fun r : ℝ ↦ (x.1 + r, fun i ↦ x.2 i + r)) := by fun_prop
    simpa using hC.tendsto 0
  obtain ⟨r, hr, hp⟩ := ((hT.eventually (ht.mem_nhds hx)).and self_mem_nhdsWithin).exists
  exact ⟨_, hr, lt_add_of_pos_right _ hp, fun _ ↦ lt_add_of_pos_right _ hp⟩

/-- Almost every age in a lower set belongs to a rectangle from `corners`. -/
lemma corners_cover (h : ℝ) (a : ι → ℝ) (s : LowerSet (Age ι)) :
    ∀ᵐ x ∂ageMeasure h a, x ∈ s → ∃ n, ∃ z ∈ corners h a s n, x ∈ rect z := by
  classical
  filter_upwards [ageMeasure_ae h a, age_ae_mem_interior s] with x hx hi
  intro hm
  have ho := (isOpen_ageBox (h := h) (a := a)).inter
    (isOpen_interior (s := (s : Set (Age ι))))
  obtain ⟨y, hy, he⟩ := exists_strict_mono_mem ho ⟨hx, hi hm⟩
  have hs : IsOpen (Ioi x.1 ×ˢ (univ.pi fun i ↦ Ioi (x.2 i))) :=
    isOpen_Ioi.prod (isOpen_set_pi (toFinite _) fun _ _ ↦ isOpen_Ioi)
  obtain ⟨j, ⟨hj, hi'⟩, hj₁, hj₂⟩ := (TopologicalSpace.denseRange_denseSeq _).exists_mem_open
    (ho.inter hs) ⟨y, hy, he.1, fun i _ ↦ he.2 i⟩
  refine ⟨j+1, _, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩, hj, interior_subset hi'⟩,
    mem_rect.mpr ⟨hj₁, fun i ↦ hj₂ i trivial⟩⟩

lemma corners_ae_eq (h : ℝ) (a : ι → ℝ) (s : LowerSet (Age ι)) :
    ((⨆ n, ⨆ z ∈ corners h a s n, rect z : LowerSet (Age ι)) : Set (Age ι))
      =ᵐ[ageMeasure h a] (s : Set (Age ι)) := by
  simp only [eventuallyEqSet_iff, LowerSet.coe_iSup, mem_iUnion]
  filter_upwards [corners_cover h a s] with x hx
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨n, z, hz, hx⟩
    exact rect_le (corners_spec hz).2 hx
  · obtain ⟨n, z, hz, hx⟩ := hx hm
    exact ⟨n, z, hz, hx⟩

end Age
end OAI.NumberTheory.BSD.C04
