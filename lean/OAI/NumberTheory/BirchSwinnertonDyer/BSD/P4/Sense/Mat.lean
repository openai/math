module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

abbrev fplus := (R.refine p).fplus S.n

abbrev mat : Sh I (SBase p I) (Obj S.P) := S.fplus.mat S.B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
