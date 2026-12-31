module

public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-! A compact Lusin theorem, via inner regularity for the graph measure. -/

@[expose] public section
noncomputable section

namespace OAI.MeasureTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

theorem lusin_compact {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    {f : X → Y} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ (s \ K) < ε ∧ ContinuousOn f K := by
  let Γ := Prod.fst ⁻¹' s ∩ {p : X × Y | f p.1 = p.2}
  have hΓ : MeasurableSet Γ :=
    (hs.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  let g (x) := (x, f x)
  have hg : Measurable g := measurable_id.prodMk hf
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hfin.lt_top⟩
  let ν := (μ.restrict s).map g
  obtain ⟨K, hK, hc, h⟩ := hΓ.exists_isCompact_sdiff_lt (measure_ne_top ν _) hε
  refine ⟨Prod.fst '' K, image_subset_iff.mpr (hK.trans inter_subset_left),
    hc.image continuous_fst, ?_, ?_⟩
  · have hm := hΓ.diff hc.measurableSet
    dsimp only [ν] at h
    rw [Measure.map_apply hg hm, Measure.restrict_apply (hm.preimage hg)] at h
    refine lt_of_le_of_lt (measure_mono ?_) h
    exact fun x hx ↦ ⟨⟨⟨hx.1, rfl⟩, fun hh ↦ hx.2 ⟨g x, hh, rfl⟩⟩, hx.1⟩
  · rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨_, ((hc.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨p, hp, rfl⟩⟩
      have : p.2 ∈ t := ((hK hp).2 : f p.1 = p.2) ▸ (hx : f p.1 ∈ t)
      exact ⟨⟨p, ⟨hp, this⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, ht⟩, rfl⟩, hm⟩
      have : f p.1 ∈ t := ((hK hp).2 : f p.1 = p.2).symm ▸ (ht : p.2 ∈ t)
      exact ⟨this, hm⟩

end OAI.MeasureTheory.Langlands
