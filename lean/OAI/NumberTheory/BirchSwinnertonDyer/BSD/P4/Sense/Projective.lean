module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SenseBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} (S : Sense R p I)

abbrev support := (R.refine p).palettePlus S.n S.B.s

/-- Projective category of the sensor. -/
abbrev P := Log.RawOver S.support

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
