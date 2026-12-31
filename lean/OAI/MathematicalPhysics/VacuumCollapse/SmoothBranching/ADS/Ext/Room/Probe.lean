module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Probing recovery at a sharp rate

In the arc calculus `Hol f S` means that `f` sends arcs contained in
`S` to arcs. For the radial renewal across the exposed faces we
want a more selective class of arcs: e.g. the depth might be allowed
much less movement than the other variables. We'll work with
arbitrary sets `r` of probes for this, requiring *fatness*
(stability by small translations) to deal with derivatives.

For the uses on elliptic stations we'll control when a probe can be
extended to register movement also for nearby observations; for the
uses through beams, when amplitude transport can extend through it.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
variable [Zoom]

/-- Viewer coordinate (for the slow clock) and spacetime. -/
abbrev Pin := K × (Fin 4 → K)

abbrev Roger := Set (K → Pin)

/-- Analytic when evaluated along specified probes. -/
def On (r : Roger) {E : Type} [Arcs E] (f : Pin → E) : Prop :=
  ∀ a ∈ r, Arc (fun t => f (a t))

structure Test (r : Roger) : Prop where
  arc : On r id
  fat : ∀ a ∈ r, ∃ p : ℝ, ∀ b : Pin, High p b → (fun t => a t + b) ∈ r

variable {r s : Roger} {E : Type} [Arcs E] {f : Pin → E}

theorem On.mono (h : On r f) (hs : s ⊆ r) : On s f :=
  fun _ ha => h _ (hs ha)

theorem on_union : On (r ∪ s) f ↔ On r f ∧ On s f :=
  ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
   fun h a ha => Or.elim ha (h.1 a) (h.2 a)⟩

theorem Test.union (hr : Test r) (hs : Test s) : Test (r ∪ s) where
  arc := on_union.mpr ⟨hr.arc, hs.arc⟩
  fat a ha := by
    rcases ha with h | h
    · obtain ⟨p, hp⟩ := hr.fat a h
      exact ⟨p, fun b hb => .inl (hp b hb)⟩
    · obtain ⟨p, hp⟩ := hs.fat a h
      exact ⟨p, fun b hb => .inr (hp b hb)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
