module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Office

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Surf

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def walkOffice (x y : I) (j : Job p ι) : S.WalkOffice x y j := by
  exact S.officeImpl x y j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
