module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap

/-!
# Transporting motions (data)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R S : Arith} {P : PrimePlaces R} {G : Type}

/-- Motion induced on an extension. -/
def PrimeMotion.extend (d : PrimeMotion P G) (m : Arith.Map R S) (Q : PrimePlaces S) :
    PrimeMotion Q G := ⟨d.retained, fun p => d.h p ∘ m.eval _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
