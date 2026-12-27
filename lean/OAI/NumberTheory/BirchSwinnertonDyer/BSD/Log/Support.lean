module

public import Mathlib.Algebra.Ring.Subring.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

/-- A monotone assignment of subrings, commuting on disjoint sets. -/
structure Support (A R : Type*) [Ring R] where
  atSet : Set A → Subring R
  mono : Monotone atSet
  commute : ∀ {s t}, Disjoint s t → ∀ x ∈ atSet s, ∀ y ∈ atSet t, Commute x y

variable {A R : Type*} [Ring R]

instance : CoeFun (Support A R) (fun _ => Set A → Subring R) := ⟨Support.atSet⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
