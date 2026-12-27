module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeCore
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # A local criterion for lower semicontinuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  {μ : Measure X} {U : Set X}
  {ι : Type*} {l : Filter ι} {ν : ι → Measure X}

lemma liminf_add_ge (f g : ι → ℝ≥0∞) :
    liminf f l + liminf g l ≤ liminf (fun i ↦ f i + g i) l := by
  let A := {a | ∀ᶠ i in l, a ≤ f i}
  let B := {b | ∀ᶠ i in l, b ≤ g i}
  have : Nonempty A := ⟨0,.of_forall fun _ ↦ zero_le⟩
  have : Nonempty B := ⟨0,.of_forall fun _ ↦ zero_le⟩
  change sSup A + sSup B ≤ _
  rw [sSup_eq_iSup', sSup_eq_iSup', ENNReal.iSup_add]
  refine iSup_le fun a ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun b ↦ le_liminf_of_le (h:= ?_)
  filter_upwards [a.property,b.property] with i ha hb using add_le_add ha hb

omit [T2Space X] [BorelSpace X] in
lemma measure_open_add_le (hU : IsOpen U) {a b : ℝ≥0∞}
    (h : ∀ K, IsCompact K → K ⊆ U → μ K + a ≤ b) : μ U + a ≤ b := by
  have := hU.locallyCompactSpace
  have e : (⋃ n, Subtype.val '' compactCovering U n) = U := by
    rw [← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_val]
  have hm : Monotone (fun n ↦ Subtype.val '' compactCovering U n) :=
    fun i j hij ↦ image_mono (compactCovering_subset _ hij)
  rw [← e,hm.measure_iUnion,ENNReal.iSup_add]
  exact iSup_le fun n ↦ h _ ((isCompact_compactCovering ..).image continuous_subtype_val)
    (image_subset_iff.mpr fun x _ ↦ x.property)

omit [T2Space X] [BorelSpace X] in
lemma measure_open_le (hU : IsOpen U) {a : ℝ≥0∞}
    (h : ∀ K, IsCompact K → K ⊆ U → μ K ≤ a) : μ U ≤ a := by
  rw [← add_zero (μ U)]
  exact measure_open_add_le hU (fun K hK hsub ↦ by simpa using h K hK hsub)

/-- Local lower semicontinuity. Neither sequence nor limit measure need be locally finite. -/
lemma measure_lsc_local (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ v ∈ 𝓝 x, ∀ K w, IsCompact K → IsOpen w → K ⊆ w → w ⊆ U → w ⊆ v →
      μ K ≤ liminf (fun i ↦ ν i w) l) :
    μ U ≤ liminf (fun i ↦ ν i U) l := by
  let P (v : Set X) := ∀ w, IsOpen w → w ⊆ v → μ w ≤ liminf (fun i ↦ ν i w) l
  have union {v₁ v₂} (h₁ : IsOpen v₁) (h₂ : IsOpen v₂) (p₁ : P v₁) (p₂ : P v₂) : P (v₁ ∪ v₂) := by
    intro w hw hw'
    rw [← measure_inter_add_sdiff w h₁.measurableSet]
    refine measure_open_add_le (hw.inter h₁) fun K hK hK' ↦ ?_
    obtain ⟨L,hL,hKL,hL'⟩ := exists_compact_between hK (hw.inter h₁) hK'
    let W := (w ∩ v₂) \ L
    have hW : IsOpen W := (hw.inter h₂).sdiff hL.isClosed
    have hsub : w \ v₁ ⊆ W := fun _ hx ↦
      ⟨⟨hx.1,(hw' hx.1).resolve_left hx.2⟩, fun hm ↦ hx.2 (hL' hm).2⟩
    refine le_trans (add_le_add
      ((measure_mono hKL).trans (p₁ _ isOpen_interior (fun _ hx ↦ (hL' (interior_subset hx)).2)))
      ((measure_mono hsub).trans (p₂ _ hW (fun _ hx ↦ hx.1.2)))) ?_
    refine (liminf_add_ge _ _).trans (liminf_le_liminf (Eventually.of_forall fun i ↦ ?_))
    rw [← measure_union (Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 (interior_subset hx))) hW.measurableSet]
    exact measure_mono (union_subset (fun _ hx ↦ (hL' (interior_subset hx)).1) (fun _ hx ↦ hx.1.1))
  refine measure_open_le hU fun K hK hKU ↦ ?_
  suffices H : ∃ v, IsOpen v ∧ K ⊆ v ∧ v ⊆ U ∧ P v by
    obtain ⟨v,hv,hkv,hvu,hp⟩ := H
    exact (measure_mono hkv).trans ((hp _ hv .rfl).trans (liminf_le_liminf (.of_forall fun _ ↦ measure_mono hvu)))
  refine hK.induction_on (p:=fun s ↦ ∃ v, IsOpen v ∧ s ⊆ v ∧ v ⊆ U ∧ P v) ?_ ?_ ?_ ?_
  · exact ⟨∅,isOpen_empty,.rfl,empty_subset _,fun w _ hw ↦ by simp [subset_empty_iff.mp hw]⟩
  · rintro _ _ hst ⟨v,hv,htv,hvu,hp⟩
    exact ⟨v,hv,hst.trans htv,hvu,hp⟩
  · rintro _ _ ⟨_,hv,hsv,hvu,hp⟩ ⟨_,hv',htv,hvu',hp'⟩
    exact ⟨_,hv.union hv',union_subset_union hsv htv,union_subset hvu hvu',union hv hv' hp hp'⟩
  · intro x hx
    obtain ⟨v,hv,h⟩ := h x (hKU hx)
    obtain ⟨t,htv,ht,hxt⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds (hKU hx)) hv)
    exact ⟨t,mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt),t,ht,.rfl,htv.trans inter_subset_left,
      fun w hw hwt ↦ measure_open_le hw (fun k hk hkw ↦
        h k w hk hw hkw (hwt.trans (htv.trans inter_subset_left)) (hwt.trans (htv.trans inter_subset_right)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
