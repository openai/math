module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardImpl

/-!
# Accurate matrix certificates on boards

All tests are needed only on labels present, i.e. positive on
each of the pins and each of the spokes. The equation then holds
on the indicated slot, including when imposing further cuts.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {B : WBoard I} {ps : List (Cut (STw p I))}

lemma bright_board (h : B.WFAt p) :
    S.Bright (B.scuts p) := by
  exact Impl.bright_board S h

lemma regular_board (h : B.WFAt p) (x : Wrd I) :
    QSlot.Regular (S.X x) (B.scuts p) := by
  exact Impl.regular_board S h x

lemma listens_board (h : B.WFAt p) (hr : S.Restr (B.scuts p) ps)
    {k} (hk : B.Fits k) :
    S.Listens ps k := by
  exact Impl.listens_board S h hr hk

lemma accurate_board (h : B.WFAt p) (hr : S.Restr (B.scuts p) ps) :
    S.Accurate B.Fits ps B.Labels := by
  exact Impl.accurate_board S h hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
