module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Program
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem program_X (x : Wrd I) : (S.program x).X = S.X x := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
