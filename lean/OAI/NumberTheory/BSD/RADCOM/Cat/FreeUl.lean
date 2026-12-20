module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Countably incomplete ultrafilters for rank limits

Reexport `OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Free`. This property, somewhat
stronger than non-principality, permits a convenient countable diagonalization.

Provide also `fubiniUl` (outer index first), used to flatten iterated limits.
-/

@[expose] public section

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ : Type*}

/-- Countable incompleteness (we have a map into ℕ tending to infinity). -/
abbrev FreeUl (U : Ultrafilter ι) := UL.Free U

namespace FreeUl

export UL (diagonal)
export UL.Free (of_nat exists_tendsto)

/-- Countable incompleteness transfers against an ultrafilter map. -/
theorem of_tendsto {U : Ultrafilter ι} {V : Ultrafilter κ} [FreeUl U] {f : κ → ι}
    (h : Tendsto f V U) : FreeUl V := by
  obtain ⟨g, hg⟩ := UL.Free.exists_tendsto (U := U)
  exact ⟨g ∘ f, hg.comp h⟩

/-- Invariance under equivalence. -/
instance map {U : Ultrafilter ι} [FreeUl U] (e : ι ≃ κ) : FreeUl (U.map e) := by
  apply of_tendsto (U := U) (f := e.symm)
  rw [Tendsto, Ultrafilter.coe_map, map_map]
  simp

/-- On ℕ this is just escaping to infinity. -/
theorem le_atTop (U : Ultrafilter ℕ) [FreeUl U] : (U : Filter ℕ) ≤ atTop := by
  obtain ⟨f, hf⟩ := UL.Free.exists_tendsto (U := U)
  apply tendsto_id'.mp
  apply tendsto_atTop.2
  intro n
  let m := (Finset.range n).sup f
  filter_upwards [hf.eventually (eventually_gt_atTop m)] with i hi
  exact le_of_not_gt fun h => hi.not_ge (Finset.le_sup (f := f) (Finset.mem_range.mpr h))

end FreeUl

/-- Fubini composition, outer index first. -/
def fubiniUl (U : Ultrafilter ι) (V : ι → Ultrafilter κ) : Ultrafilter (ι × κ) :=
  U.bind fun i => (V i).map (Prod.mk i)

namespace fubiniUl

variable {U : Ultrafilter ι} {V : ι → Ultrafilter κ}

lemma eventually {P : ι × κ → Prop} :
    (∀ᶠ ij in (fubiniUl U V : Filter _), P ij) ↔
      ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), P (i,j) := Iff.rfl

lemma tendsto_fst : Tendsto (@Prod.fst ι κ) (fubiniUl U V) U := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hs] with i hi
  exact Eventually.of_forall fun _ => hi

instance [FreeUl U] : UL.Free (fubiniUl U V) := FreeUl.of_tendsto tendsto_fst

/-- An iterated limit gives the limit along the composite ultrafilter. -/
theorem tendsto {X : Type*} [TopologicalSpace X] {f : ι × κ → X} {g : ι → X} {x : X}
    (h : ∀ᶠ i in (U : Filter _), Tendsto (fun j => f (i,j)) (V i) (𝓝 (g i)))
    (hg : Tendsto g U (𝓝 x)) :
    Tendsto f (fubiniUl U V) (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hg.eventually (eventually_eventually_nhds.2 hs), h] with i hi hf
  exact hf.eventually hi

end fubiniUl
end OAI.NumberTheory.BSD.RADCOM
