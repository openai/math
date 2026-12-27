module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Core
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Wind

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch
variable {R : Realization} [R.World] {p : Nat.Primes}

public lemma wind_eq (S : Sense R p Unit) (w : Wrd Unit) {d} (f : R.OSat S.dir d) :
    S.wind w f = S.breezeOp w f := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
