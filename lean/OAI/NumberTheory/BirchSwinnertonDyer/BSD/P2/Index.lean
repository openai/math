module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Coded
public import Mathlib.Logic.Small.Basic

/-!
Size convention for indexing the simultaneous pencil family.
We let the geometric constructors enumerate the points on their curves
by a common type (equivalent via countable infinitude; this is not
intended to give a preferred enumeration).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- A pencil, with width and repetition index. Simultaneous realization takes
algebraic inputs satisfying geometric hypotheses; defining the slot type does
not require bundling those hypotheses. -/
structure PencilSlot where
  P : Pencil
  coded : P.Coded
  a : ℚ
  pos : 0 < a
  tag : ℕ

instance : Small.{0} PencilSlot := by
  refine small_of_injective
    (β := {P : Pencil // P.Coded} × ℚ × ℕ)
    (f := fun s => (⟨s.P, s.coded⟩, s.a, s.tag)) ?_
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  injections
  subst_vars; rfl

abbrev JetIndex := (s : PencilSlot) × s.P.Point

example : Small.{0} JetIndex := inferInstance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
