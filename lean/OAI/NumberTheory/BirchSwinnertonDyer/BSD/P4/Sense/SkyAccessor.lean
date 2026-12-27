module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.XAccessor
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem good_sky (x : Wrd I) :
    ∃ η : ∀ l, Splice S.scalar (S.sliceSky x l) (S.grid x l),
      ∀ {l m} (h : l ≤ m) k hl hm a, ((η m).out k hm a).prepend
        (LegTwist.promote (S.X x) h) = (η l).out k hl a := by
  exact S.skyImpl_good x _ (S.program_X x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
