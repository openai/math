module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Completely split primes in a number field
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A rational prime splits completely if it has only degree-one places over it,
all with ramification index one. -/
def CompletelySplit (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.p = p → v.q = p.val ∧ v.absRamIdx = 1

end OAI.NumberTheory.Langlands
