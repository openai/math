module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Availability of paired restriction. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

class OfferAPI : Prop where
  plan (o : OrdFrame) (T : PlaceTower) (B : Base) [B.Valid] :
    ∃ M : Machine o T, M.Offer B

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
