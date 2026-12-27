module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Bias
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GuardFlow

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Refined slice frame (arbitrary word and leg vector). -/
theorem frame (x : Wrd I) (l : I → Leg) :
    IsFrame (x.bias Letter.hi l) (-x.bias Letter.lo l) FrameRule
      (RΓ (S.slice x l)) := by
  exact S.frame_slice x l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
