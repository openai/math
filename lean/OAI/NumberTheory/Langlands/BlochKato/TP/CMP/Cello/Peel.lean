module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Segments
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Peeling corrections along a lower set
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
variable {α : Type*}

/-- Zero at a family of tests. We give the explicit membership predicate. -/
def vanishOn (ker : α → Submodule R M) (X : Set α) : Submodule R M where
  carrier := {x | ∀ a ∈ X, x ∈ ker a}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hx hy a ha := (ker a).add_mem (hx a ha) (hy a ha)
  smul_mem' r _ hx a ha := (ker a).smul_mem r (hx a ha)

lemma vanishOn_anti (ker : α → Submodule R M) : Antitone (vanishOn ker) :=
  fun _ _ h _ hx a ha => hx a (h ha)

lemma vanishOn_mono {k l : α → Submodule R M} {s : Set α}
    (h : ∀ a ∈ s, k a ≤ l a) : vanishOn k s ≤ vanishOn l s :=
  fun _ hx a ha => h a ha (hx a ha)

lemma vanishOn_insert (ker : α → Submodule R M) (a : α) (s : Set α) :
    vanishOn ker (insert a s) = ker a ⊓ vanishOn ker s :=
  Submodule.ext (fun _ => Set.forall_mem_insert)

namespace Segments.Part

variable [PartialOrder α] {s X : Set α}

/-- If elements vanishing on a segment can be matched by elements
of G there and on the next test, then such corrections suffice to
match everywhere. -/
lemma peel (hs : Part X s) (hf : X.Finite)
    (ker : α → Submodule R M) (G : Submodule R M)
    (step : ∀ t, s ⊆ t → ∀ a, Next X t a →
      ∀ x ∈ vanishOn ker t, ∃ y ∈ G, y ∈ vanishOn ker t ∧ x - y ∈ ker a) :
    ∀ x ∈ vanishOn ker s, ∃ y ∈ G, x - y ∈ vanishOn ker X := by
  refine hs.back hf
    (fun t => ∀ x ∈ vanishOn ker t, ∃ y ∈ G, x - y ∈ vanishOn ker X)
    (fun x hx => ⟨0, G.zero_mem, by simpa using hx⟩)
    (fun t hut a h ih x hx => ?_)
  obtain ⟨y,gy,hy,e⟩ := step t hut a h x hx
  obtain ⟨z,gz,hz⟩ := ih (x-y) (by
    rw [vanishOn_insert]
    exact ⟨e,(vanishOn ker t).sub_mem hx hy⟩)
  exact ⟨y+z,G.add_mem gy gz, by rwa [← sub_sub]⟩

lemma peel_le (hs : Part X s) (hf : X.Finite)
    (ker : α → Submodule R M) {G : Submodule R M}
    (hG : vanishOn ker X ≤ G)
    (step : ∀ t, s ⊆ t → ∀ a, Next X t a →
      ∀ x ∈ vanishOn ker t, ∃ y ∈ G, y ∈ vanishOn ker t ∧ x - y ∈ ker a) :
    vanishOn ker s ≤ G := by
  intro x hx
  obtain ⟨y,hy,e⟩ := hs.peel hf ker G step x hx
  simpa using G.add_mem (hG e) hy

/-- For a pair of readings, stronger (`full`) and weaker (`ker`),
an element weakly vanishing on an initial segment can be
matched weakly everywhere by an element strongly vanishing on
that segment. It suffices to be able to do this for one-test extensions. -/
lemma peel_lift (hs : Part X s) (hf : X.Finite)
    (ker full : α → Submodule R M)
    (hle : ∀ a ∈ X, full a ≤ ker a)
    (step : ∀ t a, Next X t a →
      ∀ x ∈ vanishOn ker t, ∃ y ∈ vanishOn full t, x - y ∈ ker a) :
    ∀ x ∈ vanishOn ker s, ∃ y ∈ vanishOn full s, x - y ∈ vanishOn ker X := by
  apply hs.peel hf
  intro t hst a h x hx
  obtain ⟨y,hy,e⟩ := step t a h x hx
  exact ⟨y, vanishOn_anti full hst hy,
    vanishOn_mono (fun _ hb => hle _ (h.old.sub hb)) hy, e⟩

end Segments.Part

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
