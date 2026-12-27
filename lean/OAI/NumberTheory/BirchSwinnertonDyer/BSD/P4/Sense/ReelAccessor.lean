module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReelCore
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Reel

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I]

lemma Sense.reel_eq (S : Sense R p I) : S.reel = S.reelCore := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
