module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Entails

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem slice_isPMat (x : Wrd I) (l : I → Leg) :
    IsPMat (SBase.rays p I) (S.slice x l) := by
  exact S.slice_pMat x l

theorem isPMat (x : Wrd I) : IsPMat S.rays (S.X x) :=
  (LegTwist.isPMat_iff ..).mpr (S.slice_isPMat x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
