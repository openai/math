module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseSeed
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem base_inv : S.base.inv = (S.fixed 1 0).out0 S.clears_base () := by
  exact S.baseSeed.property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
