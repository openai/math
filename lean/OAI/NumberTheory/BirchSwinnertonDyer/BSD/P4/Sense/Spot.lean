module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Construction

/-! Joint window comparison with the scalar, paying only spectator shifts. -/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Spotlight comparison. No choice compatibility is needed; use for reflection. -/
noncomputable opaque spot (x : Wrd I) (l : I → Leg) (is : List I) :
    Spotlight S.scalar (S.sliceSky x l) x.ι is := by
  exact Classical.choice ((S.fixed x l).spotlight is (S.built_grid x l))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
