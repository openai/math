module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Realizing regular measures on their support
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace OAI.MeasureTheory.Langlands.RadonCarrier

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem support_ae (μ : Measure X) [μ.Regular] : μ.support ∈ ae μ := by
  change μ μ.supportᶜ = 0
  by_contra! h
  obtain ⟨K,hK,c,pos⟩ := Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  have aux : ∀ x ∈ K, ∃ U ∈ 𝓝 x, μ U = 0 :=
    fun _ hx => Measure.notMem_support_iff_exists.mp (hK hx)
  choose! U hU z using aux
  obtain ⟨s,hs,hKs⟩ := c.elim_nhds_subcover U hU
  exact pos.ne' (measure_mono_null hKs (measure_biUnion_null_iff s.countable_toSet |>.mpr
    (fun x hx => z x (hs x hx))))

def law (μ : Measure X) : Measure μ.support := μ.comap Subtype.val

variable [BorelSpace X] (μ : Measure X) [μ.Regular]

theorem map_law : (law μ).map Subtype.val = μ := by
  rw [law, map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (support_ae μ)

instance : (law μ).IsOpenPosMeasure := by
  constructor
  rintro _ ⟨v,hv,rfl⟩ ⟨x,hx⟩
  rw [← Measure.map_apply measurable_subtype_coe hv.measurableSet, map_law]
  exact ((Measure.mem_support_iff_forall _).mp x.2 _ (hv.mem_nhds hx)).ne'

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ) :=
  ⟨by simpa [Measure.map_apply measurable_subtype_coe] using congrArg (· univ) (map_law μ)⟩

instance [T2Space X] [IsProbabilityMeasure μ] : (law μ).Regular := by
  have hm : MeasurableEmbedding (Subtype.val : μ.support → X) :=
    MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet
  have : (law μ).InnerRegular := by
    refine ⟨Measure.InnerRegular.innerRegular.comap hm
      (fun _ h => hm.measurableSet_image' h) ?_⟩
    intro K hK c
    rwa [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_iff.mpr hK]
  infer_instance

variable {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [T2Space Z]

theorem regular_map [IsFiniteMeasure μ] {f : X → Z} (hf : Continuous f) :
    (μ.map f).Regular := by
  have : (μ.map f).InnerRegular := Measure.InnerRegular.map_of_continuous hf
  infer_instance

omit [μ.Regular] in
/-- Uniqueness as a continuous lift once the pushforward is known. -/
theorem lift [CompactSpace Y] {ν : Measure Y} [μ.IsOpenPosMeasure]
    {f : X → Z} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (inj : Function.Injective g) (e : μ.map f = ν.map g) :
    ∃ h : X → Y, Continuous h ∧ μ.map h = ν ∧ g ∘ h = f := by
  have emb := hg.isClosedEmbedding inj
  have ex (x : X) : f x ∈ range g := by
    by_contra h
    have o := emb.isClosed_range.isOpen_compl
    have pos := (o.preimage hf).measure_pos μ ⟨x,h⟩
    rw [← Measure.map_apply hf.measurable o.measurableSet, e,
      Measure.map_apply hg.measurable o.measurableSet] at pos
    simp at pos
  choose h hh using ex
  have eq : g ∘ h = f := funext hh
  have c : Continuous h := emb.isInducing.continuous_iff.mpr (by rwa [eq])
  refine ⟨h, c, emb.measurableEmbedding.map_injective ?_, eq⟩
  rw [Measure.map_map hg.measurable c.measurable, eq, e]

end OAI.MeasureTheory.Langlands.RadonCarrier
