module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import Mathlib.Data.Nat.Prime.Defs

/-! Places used for arithmetic transfers (data). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

/-- Places indexed by rational primes, with specialization data.
Entries for omitted primes are unused (one can repeat any of the places there). -/
structure PrimePlaces (R : Arith) where
  place : Nat.Primes → R.Place
  spec (p : Nat.Primes) : Arith.Specialization (place p)

namespace PrimePlaces

variable {R : Arith} (P : PrimePlaces R)

abbrev reduce (p : Nat.Primes) (a b : ℝ) : AF R.C R.C :=
  (P.place p).reduce a b

abbrev sp (p : Nat.Primes) (a b : ℝ) (A : R.Bundle) :
    A.Cut → Sb (P.reduce p a b A.obj) :=
  (P.spec p).sp a b A

/-- The canonical specialization (for dense arithmetic categories). -/
@[instance_reducible]
def canonical (v : Nat.Primes → R.Place) : PrimePlaces R :=
  ⟨v,fun p ↦ (v p).canSpec⟩

@[simp] lemma place_canonical (v : Nat.Primes → R.Place) :
    (canonical v).place = v := rfl

end PrimePlaces
end OAI.NumberTheory.Langlands.ArithmeticIntersections
