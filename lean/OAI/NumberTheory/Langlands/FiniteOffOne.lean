module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Measures finite away from the identity

We keep these as measures on the ambient space, assigning mass zero to the removed
point. Such measures are sigma-finite under mild assumptions, and are inner regular;
of course they need *not* be outer regular!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Topology
open scoped ENNReal

variable {X Y Z : Type*} [One X] [One Y] [One Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z]

/-- Locally finite on compacta away from the puncture, extended by zero. -/
structure FiniteOffOne [TopologicalSpace X] (μ : Measure X) : Prop where
  zero : μ {1} = 0
  lt_top : ∀ {s : Set X}, IsCompact s → 1 ∉ s → μ s < ⊤

/-- Pushforward away from 1. As in the release, the result is zero if `f` is not a.e. measurable. -/
def mapOffOne (f : X → Y) (μ : Measure X) : Measure Y :=
  (mapOrZero f μ).restrict {1}ᶜ

omit [One X] in
lemma mapOffOne_eq_restrict_map {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) :
    mapOffOne f μ = (μ.map f).restrict {1}ᶜ := by
  rw [mapOffOne, mapOrZero_eq_map hf]

omit [One X] in
lemma mapOffOne_apply {μ : Measure X} {f : X → Y} (hf : Measurable f) {s : Set Y}
    (hs : MeasurableSet s) (hne : 1 ∉ s) : (mapOffOne f μ) s = μ (f ⁻¹' s) := by
  have : s ⊆ {1}ᶜ := subset_compl_singleton_iff.mpr hne
  rw [mapOffOne_eq_restrict_map hf.aemeasurable, Measure.restrict_apply hs, inter_eq_left.mpr this, Measure.map_apply hf hs]

omit [One X] in
@[simp] lemma mapOffOne_one [MeasurableSingletonClass Y] (μ : Measure X) (f : X → Y) :
    (mapOffOne f μ) {1} = 0 := by simp [mapOffOne]

lemma ext_offOne [MeasurableSingletonClass X] {μ ν : Measure X} (h₀ : μ {1} = ν {1})
    (h : ∀ s : Set X, MeasurableSet s → 1 ∉ s → μ s = ν s) : μ = ν := by
  ext s hs
  by_cases hs₁ : 1 ∈ s
  · have hss : {1} ⊆ s := singleton_subset_iff.mpr hs₁
    rw [← measure_inter_add_sdiff s (measurableSet_singleton 1) (μ := μ),
        ← measure_inter_add_sdiff s (measurableSet_singleton 1) (μ := ν), inter_eq_self_of_subset_right hss,
        h₀, h _ (hs.diff (measurableSet_singleton 1)) (by simp)]
  · exact h s hs hs₁

omit [One X] in
lemma mapOffOne_comp [MeasurableSingletonClass Z] {f : X → Y} (hf : Measurable f)
    {g : Y → Z} (hg : Measurable g) (hg₁ : g 1 = 1) (μ : Measure X) :
    mapOffOne (g ∘ f) μ = mapOffOne g (mapOffOne f μ) := by
  apply ext_offOne (by simp)
  intro s hs hs₁
  have : 1 ∉ g ⁻¹' s := by simpa only [mem_preimage, hg₁]
  rw [mapOffOne_apply (hg.comp hf) hs hs₁, mapOffOne_apply hg hs hs₁,
    mapOffOne_apply hf (hg hs) this]
  rfl

omit [One X] in
lemma integral_mapOffOne {μ : Measure X} {f : X → Y} (hf : Measurable f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → E} (hg : AEStronglyMeasurable g (μ.map f)) (hg₁ : g 1 = 0) :
    ∫ y, g y ∂(mapOffOne f μ) = ∫ x, g (f x) ∂μ := by
  rw [mapOffOne_eq_restrict_map hf.aemeasurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_map hf.aemeasurable hg]
  intro y hy
  have : y = 1 := by simpa using hy
  exact this ▸ hg₁

namespace FiniteOffOne

variable [TopologicalSpace X] {μ : Measure X}

lemma restrict_eq (h : FiniteOffOne μ) : μ.restrict {1}ᶜ = μ :=
  Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff] using h.zero)

lemma map_id (h : FiniteOffOne μ) : mapOffOne id μ = μ := by
  rw [mapOffOne_eq_restrict_map measurable_id.aemeasurable, Measure.map_id, h.restrict_eq]

lemma push [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    (h : FiniteOffOne μ) {f : X → Y} (hf : IsProperMap f) (hf₁ : f 1 = 1) :
    FiniteOffOne (mapOffOne f μ) where
  zero := mapOffOne_one ..
  lt_top := by
    intro s hs hne
    rw [mapOffOne_apply hf.continuous.measurable hs.measurableSet hne]
    exact h.lt_top (hf.isCompact_preimage hs) (by simpa [hf₁])

lemma integrable [OpensMeasurableSpace X] (h : FiniteOffOne μ)
    {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) (hc : HasCompactSupport f) (hne : 1 ∉ tsupport f) :
    Integrable f μ := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_closure : _ ⊆ tsupport f)]
  have : IsFiniteMeasure (μ.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr (h.lt_top hc hne).ne
  change Integrable f (μ.restrict (tsupport f))
  exact hf.integrable_of_hasCompactSupport hc

local notation "P" => ({1}ᶜ : Set X)
local notation "ι" => (Subtype.val : ↑P → X)

variable [T2Space X] [BorelSpace X]

private lemma emb : MeasurableEmbedding ι :=
  MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl

lemma map_comap (h : FiniteOffOne μ) : (μ.comap ι).map ι = μ := by
  rw [emb.map_comap, Subtype.range_coe, h.restrict_eq]

lemma comap (h : FiniteOffOne μ) : IsFiniteMeasureOnCompacts (μ.comap ι) := by
  constructor
  intro s hs
  rw [emb.comap_apply]
  apply h.lt_top (hs.image continuous_subtype_val)
  rintro ⟨x, -, he⟩
  exact x.2 he

variable [LocallyCompactSpace X] [SecondCountableTopology X]

lemma sigmaFinite (h : FiniteOffOne μ) : SigmaFinite μ := by
  rw [← h.map_comap]
  let := h.comap
  have : LocallyCompactSpace ↑P := isClosed_singleton.isOpen_compl.locallyCompactSpace
  exact emb.sigmaFinite_map

lemma innerRegular (h : FiniteOffOne μ) : μ.InnerRegular := by
  let := h.sigmaFinite
  infer_instance

end FiniteOffOne

end OAI.NumberTheory.Langlands
