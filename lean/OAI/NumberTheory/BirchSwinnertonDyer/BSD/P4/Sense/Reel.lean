module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masking
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReelCore

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

variable [Finite I] [LinearOrder I]

/-- Phase masks and columns, at a fixed sensor. -/
noncomputable def Sense.reel (S : Sense R p I) : S.Reel := by
  exact S.reelCore

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
