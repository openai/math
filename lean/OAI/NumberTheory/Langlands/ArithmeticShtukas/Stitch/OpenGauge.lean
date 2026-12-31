module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Smooth
import Mathlib.MeasureTheory.Group.Measure

/-!
# Gauge transfer to an open subgroup
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open Filter MeasureTheory Topology Detect.Extract

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

lemma gauge_comap {H : Subgroup G} (o : IsOpen (H : Set G))
    {μ : Measure G} [μ.IsHaarMeasure] {l : G → ℝ} (L : Gauge μ l) :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ Nonempty (Gauge ν (fun x : H => l x)) := by
  have k : IsOpenEmbedding (Subtype.val : H → G) := o.isOpenEmbedding_subtypeVal
  let ν := μ.comap (Subtype.val : H → G)
  refine ⟨ν,Measure.IsHaarMeasure.comap μ (mH := by infer_instance) (f := H.subtype) k,?_⟩

  obtain ⟨r,hr,h⟩ := L.basis _ (o.mem_nhds H.one_mem)
  let δ := min r L.δ
  have img (s : ℝ) (hs : s ≤ δ) :
      Subtype.val '' {x : H | l x ≤ s} = {x | l x ≤ s} := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro (hx : l x ≤ s)
      exact ⟨⟨x, h _ ((hx.trans hs).trans (min_le_left ..))⟩, hx, rfl⟩
  have vol (s : ℝ) (hs : s ≤ δ) :
      ν.real {x : H | l x ≤ s} = μ.real {x | l x ≤ s} := by
    unfold ν Measure.real
    rw [k.measurableEmbedding.comap_apply, img s hs]

  refine ⟨{
    nonneg := fun g => L.nonneg g
    one := L.one
    cont := L.cont.comp continuous_subtype_val
    basis := ?_
    C := L.C
    pos := L.pos
    triangle := fun g h => L.triangle g h
    δ := δ
    δpos := lt_min hr L.δpos
    compact := ?_
    vol_pos := ?_
    double := ?_
  }⟩
  · intro U hU
    obtain ⟨s,hs,b⟩ := L.basis _ (k.isOpenMap.image_mem_nhds hU)
    refine ⟨s,hs,fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := b x hx
    exact Subtype.ext e ▸ hy
  · intro s hs
    rw [k.isEmbedding.isCompact_iff, img s hs]
    exact L.compact s (hs.trans (min_le_right ..))
  · intro s hs hp
    rw [vol s hs]
    exact L.vol_pos s (hs.trans (min_le_right ..)) hp
  · intro s hs hp
    rw [vol s hs, vol (s/2) ((half_lt_self hp).le.trans hs)]
    exact L.double s (hs.trans (min_le_right ..)) hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
