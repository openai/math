module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Recut

/-! Word splice maps, global in legs. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Étale coordinates at a whole word. -/
noncomputable def eta (x : Wrd I) : Splice (S.sky 1) (S.sky x) (S.basis x) := by
  exact (S.etaSeed x).val

/-- Étale coordinates for insertion on the left. -/
noncomputable def attach (x y : Wrd I) :
    Splice (S.sky y) (S.sky (x*y)) (S.basis x) := by
  exact (S.attachSeed x y).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
