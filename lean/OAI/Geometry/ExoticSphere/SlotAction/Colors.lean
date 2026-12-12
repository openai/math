import OAI.Geometry.ExoticSphere.Incidence

/-!
Colors distinguish band, vertex and ambient pieces by the seams and slots they contain.
-/

namespace OAI.Geometry.ExoticSphere.SlotAction

open Incidence

inductive Color
  | band
  | vertex (i : Seam)
  | ambient (b : Bool)
  deriving DecidableEq

abbrev live : Bool → Set Seam
  | true => Set.univ
  | false => {i | i ≠ 3}

lemma lo_ne_three : ∀ s, lo s ≠ 3 := by decide

lemma low_live (s) (b : Bool) : lo s ∈ live b := by
  cases b
  exact lo_ne_three _
  trivial

lemma touches_some : ∀ i, ∃ s, Incident i s := by decide

abbrev vertices : Color → Set Seam
  | .band => ∅
  | .vertex i => {i}
  | .ambient b => live b

/-- Window edges by slot. -/
abbrev slots : Color → Set Slot
  | .band => {0}
  | .vertex i => {s | Incident i s}
  | .ambient _ => Set.univ

lemma slots_iff {c : Color} {s} (h : c ≠ .band) :
    s ∈ SlotAction.slots c ↔ lo s ∈ vertices c ∨ hi s ∈ vertices c := by
  cases c
  · exact (h rfl).elim
  · exact Iff.rfl
  · exact iff_of_true trivial (.inl (low_live ..))

lemma vertices_nonP {c : Color} {i} (h : i ∈ vertices c) : c ≠ .band := by
  rintro rfl
  exact h

end OAI.Geometry.ExoticSphere.SlotAction
