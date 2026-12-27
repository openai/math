module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.XAccessor

/-!
# Window actions on leg sensors
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open Patch

noncomputable def sky (x : Wrd I) : Skylight S.net (S.X x) := by
  exact S.skyImpl x _ (S.program_X x)

@[expose] def sliceSky (x : Wrd I) (l : I → Leg) :
    Skylight S.unet (S.slice x l) :=
  Skylight.pull (LegTwist.slice l) S.unet (S.sky x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
