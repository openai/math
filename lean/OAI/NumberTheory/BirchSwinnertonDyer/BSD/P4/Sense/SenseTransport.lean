module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Issue

/-!
# Sensor transport
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

/-- Grow axes/support. -/
noncomputable def grow (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I) :
    Txn (Obj.change (S.enlarge h.subset)) (LegTwist.inflateTMap S.ref e)
      (S.X x) ((S.withB B).X (x.reaxis e)) := by
  exact (S.issue_grow e h x).choose

/-- Reduce coefficients. -/
noncomputable def red {n} (h : n ≤ S.n) (x : Wrd I) :
    Txn (Obj.change (S.redOver h)) (TMap.id _) (S.X x) ((S.withN n).X x) := by
  exact (S.issue_red h x).choose

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

/-- Stack two disjoint systems of axes/supports. -/
noncomputable def stack (x : Wrd I) (y : Wrd J) :
    Stack (S.tensor h k hd).day (LegTwist.joinMap S.ref e f)
      (S.X x) ((S.withB B).X y)
      ((S.withB C).X (x.reaxis e * y.reaxis f)) := by
  exact (S.issue_stack e f h k hd x y).choose

/-- Stack at unit words. -/
noncomputable def square :
    Stack (S.tensor h k hd).day (LegTwist.joinMap S.ref e f)
      (S.X 1) ((S.withB B).X 1) ((S.withB C).X 1) := by
  exact (S.issue_square e f h k hd).choose

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
