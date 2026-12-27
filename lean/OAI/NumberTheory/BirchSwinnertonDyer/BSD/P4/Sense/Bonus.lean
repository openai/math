module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.BonusRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GuardFlow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bonus

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Refined slice frame with phase bonus rules. -/
theorem frameBonus (x : Wrd I) (l : I → Leg) :
    IsFrame (x.bias Letter.hi l) (-x.bias Letter.lo l) (phaseBonus p).Rule
      (RΓ (S.slice x l)) := by
  exact S.frame_bonus_slice x l ((R.refine p).frameBonus S.n S.B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
