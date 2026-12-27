module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseSeed

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Comparison base slice with refined scalar. -/
noncomputable def base : S.mat ≅ S.slice 1 0 := by
  exact S.baseSeed.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
