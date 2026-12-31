module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EvalSlot
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# At prime evaluations the scalar slots obey the sector's aperture rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

class PrimeSlotAPI : Prop where
  eval_slot {B : Base} [B.Regular] [B.R.Full] {K : GField}
    {X : B.R.Bundle} {r w : ℝ} {slot : Profile K.G → X.Cut}
    (h : IsActive (B.pal K) X r w slot)
    (p : Nat.Primes) (e : (B.prime p).Eval) :
    EvalSlot (B.prime p).canSpec e X r w slot (B.sector p e K)

namespace IsActive
export PrimeSlotAPI (eval_slot)
end IsActive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
