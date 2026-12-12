module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close


namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Arithmetic tensor price input over a single number field
in ℂ containing i. -/
public theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
public theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end OAI.NumberTheory.ExtendedRiemannHypothesis
