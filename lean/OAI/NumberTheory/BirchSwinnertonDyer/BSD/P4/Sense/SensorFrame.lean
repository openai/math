module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 SharedCat LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

lemma regular_forest {ps : List (Cut (STw p I))} {leg : Bool} (x : Wrd I)
    (h : LegTwist.Forest leg (fun q => q.val.Capped) ps) :
    QSlot.Regular (S.X x) ps :=
  ((S.flex x).downgrade (Bool.le_true leg) le_rfl).regular (S.isPMat x).toIsSheaf h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
