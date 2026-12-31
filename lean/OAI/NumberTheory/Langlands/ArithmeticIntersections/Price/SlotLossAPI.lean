module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LossSlots

/-!
# Loss slots at primes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

/-- Availability of all slot loss formulas (and prisms). -/
class SlotLossAPI : Prop where
  lossSlots {B : Base} [B.Regular] [B.R.Full] {K : GField}
    {X : B.R.Bundle} {r w : ℝ} {P : Profile K.G → X.Cut}
    (h : IsActive (B.pal K) X r w P) (p : Nat.Primes) :
    LossSlots (B.prime p).canSpec X r w P (fun e => B.sector p e K)

namespace IsActive
export SlotLossAPI (lossSlots)
end IsActive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
