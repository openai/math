module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Filter of events of asymptotically full measure

Used for Paper 1 germs (§23.7). Outer measure of the exception set must go to
zero in **absolute** terms. No finiteness hypothesis.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OAI.MeasureTheory.Langlands

variable {α β γ : Type*} [MeasurableSpace β]

/-- Filter of events whose exceptions have vanishing measure. -/
def inMeasureFilter (l : Filter α) (μ : α → Measure β) : Filter (α × β) where
  sets := {s | Tendsto (fun x => μ x (Prod.mk x ⁻¹' sᶜ)) l (𝓝 0)}
  univ_sets := by
    simp only [Set.mem_ofPred_eq, Set.compl_univ, Set.preimage_empty, measure_empty]
    exact tendsto_const_nhds
  sets_of_superset hs hst :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) (fun _ => measure_mono (Set.preimage_mono (Set.compl_subset_compl.mpr hst)))
  inter_sets {s t} hs ht := by
    simp only [Set.mem_ofPred_eq] at *
    have hadd := hs.add ht
    rw [zero_add] at hadd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun _ => zero_le) (fun x => ?_)
    rw [Set.compl_inter, Set.preimage_union]
    exact measure_union_le _ _

namespace inMeasureFilter

variable {l l' : Filter α} {μ : α → Measure β}

theorem eventually_iff {p : α × β → Prop} :
    (∀ᶠ i in inMeasureFilter l μ, p i) ↔
      Tendsto (fun x => μ x {y | ¬ p (x,y)}) l (𝓝 0) :=
  Iff.rfl

theorem mono (h : l ≤ l') : inMeasureFilter l μ ≤ inMeasureFilter l' μ :=
  fun _ hs => Tendsto.mono_left hs h

theorem tendsto_fst : Tendsto Prod.fst (inMeasureFilter l μ) l := by
  intro s hs
  change Tendsto (fun x => μ x { _y | x ∉ s }) l (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with x hx
  simp [hx]

/-- Checking full measure along germs. The last hypothesis on `v` says its
null sets include those of `inMeasureFilter`, computed along the projected
ultrafilter (not just along `l`). -/
theorem eventually_ultra {p : α × β → Prop}
    (h : ∀ v : Ultrafilter (α × β), Tendsto Prod.fst v.toFilter l →
      v.toFilter ≤ inMeasureFilter (v.map Prod.fst) μ → ∀ᶠ i in v.toFilter, p i) :
    ∀ᶠ i in inMeasureFilter l μ, p i := by
  rw [eventually_iff, tendsto_iff_ultrafilter]
  intro u hu
  rw [← eventually_iff]
  apply mem_iff_ultrafilter.mpr
  intro v hv
  have hfst := tendsto_fst.mono_left hv
  have hproj : v.map Prod.fst = u := Ultrafilter.coe_le_coe.mp hfst
  exact h v (hfst.mono_right hu) (hproj.symm ▸ hv)

theorem frequently_iff {p : α × β → Prop} :
    (∃ᶠ i in inMeasureFilter l μ, p i) ↔
      ¬ Tendsto (fun x => μ x {y | p (x,y)}) l (𝓝 0) := by
  change (¬ ∀ᶠ i in _, ¬ p i) ↔ _
  simp only [eventually_iff, not_not]

/-- Lift a point of support along a given ultrafilter. -/
theorem exists_ultra [TopologicalSpace γ] {u : Ultrafilter α}
    {f : α × β → γ} {z : γ} {p : α × β → Prop}
    (h : ∀ s ∈ 𝓝 z, ∃ᶠ i in inMeasureFilter u μ, p i ∧ f i ∈ s) :
    ∃ v : Ultrafilter (α × β), v.map Prod.fst = u ∧
      v.toFilter ≤ inMeasureFilter (v.map Prod.fst) μ ∧
      (∀ᶠ i in v.toFilter, p i) ∧ Tendsto f v.toFilter (𝓝 z) := by
  have hc : MapClusterPt z (inMeasureFilter u μ ⊓ principal {i | p i}) f :=
    mapClusterPt_iff_frequently.mpr fun s hs => frequently_inf_principal.mpr (h s hs)
  obtain ⟨v, hv, ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  obtain ⟨hv', hp⟩ := le_inf_iff.mp hv
  have hproj : v.map Prod.fst = u := Ultrafilter.coe_le_coe.mp (tendsto_fst.mono_left hv')
  exact ⟨v, hproj, hproj.symm ▸ hv', le_principal_iff.mp hp, ht⟩

/-- To check a filter discards negligible events, one need only use events
with measurable slices. -/
theorem le_iff (m : Filter (α × β)) :
    m ≤ inMeasureFilter l μ ↔
      ∀ s : α → Set β, (∀ x, MeasurableSet (s x)) →
        Tendsto (fun x => μ x (s x)) l (𝓝 0) → ∀ᶠ i in m, i.2 ∉ s i.1 := by
  refine ⟨fun h s _ hs => h (eventually_iff.mpr ?_), fun h p hp => ?_⟩
  · simpa using hs
  · let s x := toMeasurable (μ x) (Prod.mk x ⁻¹' pᶜ)
    have hs : Tendsto (fun x => μ x (s x)) l (𝓝 0) := by
      simp only [s, measure_toMeasurable]
      exact hp
    apply mem_of_superset (h s (fun _ => measurableSet_toMeasurable ..) hs)
    rintro ⟨x,y⟩ hxy
    by_contra hn
    exact hxy (subset_toMeasurable (μ x) (Prod.mk x ⁻¹' pᶜ) hn)

end inMeasureFilter
end OAI.MeasureTheory.Langlands
