module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-! # Slot descent for sensor transport -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Log SharedCat
open LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}
variable {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))} {ls : List (Cut (STw p K))}

lemma red_descends {m} (h : m ≤ S.n) (x : Wrd I)
    (hx : QSlot.Regular (S.X x) ps) (hy : QSlot.Regular ((S.withN m).X x) ps) :
    (S.red h x).Descends ps ps := by
  refine (S.red h x).descends (.id _) (S.isPMat x).toIsWeak
    ((S.withN m).isPMat x).toIsWeak (S.isPMat x).conc_high hx hy ?_
  change ∀ q, _ ↔ q ∈ ps.map id
  simp

lemma grow_descends (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I)
    (hx : QSlot.Regular (S.X x) ps)
    (hy : QSlot.Regular ((S.withB B).X (x.reaxis e)) qs)
    (cuts : ∀ q, q ∈ qs ↔ q ∈ ps.map (inflateTMap S.ref e).cut) :
    (S.grow e h x).Descends ps qs :=
  (S.grow e h x).descends (inflateTMap_rays (atlas _) _ _)
    (S.isPMat x).toIsWeak ((S.withB B).isPMat _).toIsWeak (S.isPMat x).conc_high hx hy cuts

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

lemma stack_descends (x : Wrd I) (y : Wrd J)
    (hx : QSlot.Regular (S.X x) ps)
    (hy : QSlot.Regular ((S.withB B).X y) qs)
    (hz : QSlot.Regular ((S.withB C).X (x.reaxis e * y.reaxis f)) ls)
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (inflateTMap S.ref e).cut ++
      qs.map (inflateTMap S.ref f).cut) :
    (S.stack e f h k hd x y).Descends ps qs ls :=
  (S.stack e f h k hd x y).descends_day
    (joinMap_left_rays _ _ _ (atlas _)) (joinMap_right_rays _ _ _ (atlas _))
    (S.isPMat _) ((S.withB B).isPMat _) ((S.withB C).isPMat _)
    hx hy hz cuts ((S.isPMat _).qslot hx)

lemma square_descends
    (hx : QSlot.Regular (S.X 1) ps)
    (hy : QSlot.Regular ((S.withB B).X 1) qs)
    (hz : QSlot.Regular ((S.withB C).X 1) ls)
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (inflateTMap S.ref e).cut ++
      qs.map (inflateTMap S.ref f).cut) :
    (S.square e f h k hd).Descends ps qs ls :=
  (S.square e f h k hd).descends_day
    (joinMap_left_rays _ _ _ (atlas _)) (joinMap_right_rays _ _ _ (atlas _))
    (S.isPMat _) ((S.withB B).isPMat _) ((S.withB C).isPMat _)
    hx hy hz cuts ((S.isPMat _).qslot hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
