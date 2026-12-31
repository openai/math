module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Small
public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Sketch
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Sustainable.SketchModel

/-!
# Outline of the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

/-- Representatives have bounded prices. -/
def Outline.Bounded {D : Pre (o k) k s} (L : Outline U C D) : Prop :=
  ∀ ⦃x v⦄, L.rep x v → ∃ B, ∀ᶠ j in U, (C j).h (x j) ≤ B

theorem Sustainable.outline (h : Sustainable U C) :
    ∃ (D : Pre (o k) k s) (L : Outline U C D), L.Bounded := by
  have fin : h.sketch.Local := by
    intro x v hx
    obtain ⟨p, hp⟩ := (h.small hx).support
    refine ⟨p.subtype (· ∈ s), ?_⟩
    filter_upwards [hp] with j hj i hi
    exact hj i (fun e => hi (Finset.mem_subtype.mpr e))
  let D : Pre (o k) k s :=
    { toBase := h.base
      valid := h.sketch.valid fin
      frame := fun i => Ultra.frame U.toFilter (fun j => ((C j).S i).toDraft)
        (fun j => (C j).frame i) }
  let L : Outline U C D :=
    { toSketch := h.sketch
      frame := fun _ _ => rfl
      lives := fun hx _ => h.sketch.on fin hx _ }
  exact ⟨D, L, fun _ _ hx => (h.small hx).bound⟩

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
