module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-! Valid places used for arithmetic transfers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces

variable {R : Arith} (P : PrimePlaces R)

/-- Validity on the primes in `s`. -/
structure ValidOn (s : Set Nat.Primes) : Prop where
  weight {p} : p ∈ s → (P.place p).weight = 1
  coprime {p q} : p ∈ s → q ∈ s → p ≠ q → (P.place p).Coprime (P.place q)
  spec {p} : p ∈ s → (P.spec p).Good

/-- Validity on all primes. -/
abbrev Valid : Prop := P.ValidOn Set.univ

lemma ValidOn.mono {P : PrimePlaces R} {s t} (h : P.ValidOn t) (hst : s ⊆ t) :
    P.ValidOn s where
  weight hp := h.weight (hst hp)
  coprime hp hq := h.coprime (hst hp) (hst hq)
  spec hp := h.spec (hst hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
