module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Place

/-!
# Horizontal arrows on seats
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Sense.Vote
open P2 SharedCat QSlot

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {ps qs : List (Cut (STw p I))}
variable {x y z x' y' : STw p I} {a b c : Wrd I} {f : WOp a b} {g : WOp b c}

def arrow (h : S.Vote ps x y f) : seat (S.X a) x ps ⟶ seat (S.X b) y ps :=
  (sections I _).map h.hom

@[reassoc]
theorem step_arrow (hp : S.Vote ps x y f) (hq : S.Vote qs x' y' f)
    (h : Step (S.X a) x ps x' qs) (k : Step (S.X b) y ps y' qs) :
    h.arrow ≫ hq.arrow = hp.arrow ≫ k.arrow :=
  ((sections I _).map_comp _ _).symm.trans
    ((congrArg (sections I _).map (hp.step hq h k)).trans ((sections I _).map_comp _ _))

@[simp]
theorem arrow_id (h : S.Vote ps x y (.id a)) :
    h.arrow = (Step.inc h.le).arrow :=
  congrArg (sections I _).map (hom_id h)

@[reassoc (attr := simp)]
theorem arrow_comp (h : S.Vote ps x y f) (k : S.Vote ps y z g) :
    h.arrow ≫ k.arrow = (h.comp k).arrow :=
  ((sections I _).map_comp _ _).symm.trans (congrArg _ (hom_comp h k))

end BSD.P4.Sense.Vote

end OAI.NumberTheory.BirchSwinnertonDyer
