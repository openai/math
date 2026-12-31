module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# Matching two systems of prime places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Arith.Map

variable {R S : Arith}

structure Matches (m : Map R S) (P : PrimePlaces R) (Q : PrimePlaces S)
    (s : Set Nat.Primes) : Prop where
  strong : m.Strong
  source : P.ValidOn s
  target : Q.ValidOn s
  eq {p} : p ∈ s → m.place (P.place p) = Q.place p

lemma Matches.mono {m : Map R S} {P : PrimePlaces R} {Q : PrimePlaces S}
    {s t} (h : m.Matches P Q s) (h' : t ⊆ s) : m.Matches P Q t :=
  ⟨h.strong, h.source.mono h', h.target.mono h', fun hp => h.eq (h' hp)⟩

end Arith.Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections
