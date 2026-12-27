module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Office
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WalkAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WalkAPI

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Surf

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem walkOffice_eq (x y : I) (j : Job p ι) : S.walkOffice x y j = S.officeImpl x y j := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
