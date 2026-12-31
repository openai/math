module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relax
public import OAI.NumberTheory.Langlands.Jensen.MarkOn

/-!
# Ink via relaxed lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Jensen

namespace Gate

variable [LMS.RevalueAPI.{0}] {B : Base}

/-- Include signed negative expressions. -/
def hue (m : Marking B) : Marking B :=
  m ⊔ fun p e S V _ => {x | SignedOn e.system V (m p e S V) .neg x}

variable {I : Type} {U : UFrame I} {A : I → Base}

/-- Negative lifts with correct valuation, tempered. -/
def ink (r : Base.Relay U A B) (m : ∀ i, Marking (A i)) : Marking B :=
  fun p e S V _ => {u | S.Domain V → ∀ s : (r.prime p).Sample e,
    (relax s.flue).Lift V (fun j => hue (m j.1) p j.2 S V) u}

theorem le_ink {r : Base.Relay U A B} {m m' : ∀ i, Marking (A i)}
    {n : Marking B} (le : m ≤ m') (lift : Marking.Lifts r m n) : n ≤ ink r m' := by
  intro p e S V _ _ hn dom s
  exact lift_relax ((lift p s dom hn).mono
    (.of_forall fun j => (le j.1 p j.2 S V).trans le_sup_left))

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
