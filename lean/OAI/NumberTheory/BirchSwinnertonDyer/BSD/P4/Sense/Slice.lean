module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

abbrev slice (x : Wrd I) (l : I → Leg) : Sh I (SBase p I) (Obj S.P) :=
  LegTwist.onLeg (S.X x) l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
