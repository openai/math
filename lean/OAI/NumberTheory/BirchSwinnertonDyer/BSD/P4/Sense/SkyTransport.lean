module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Filament

/-!
# Window operators and change of axes and coefficients

For stacks we give the statement for every descent to regular live slots
(as for transactions).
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

theorem grow_sky (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I) (i a) :
    (S.grow e h x).TowerRel ((S.sky x).op i a)
      (((S.withB B).sky (x.reaxis e)).op (e i) a) := by
  exact S.grow_sky_impl _ _ _ _ _

theorem red_sky {n} (h : n ≤ S.n) (x : Wrd I) (i a) :
    (S.red h x).TowerRel ((S.sky x).op i a)
      (((S.withN n).sky x).op i (S.reduceA h a)) := by
  exact S.red_sky_impl _ _ _ _

open QSlot

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s) (x : Wrd I) (y : Wrd J)
variable {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))} {us : List (Cut (STw p K))}
variable (rp : Regular (S.X x) ps) (rq : Regular ((S.withB B).X y) qs)
  (ru : Regular ((S.withB C).X (x.reaxis e * y.reaxis f)) us)
variable {T : Stack (S.tensor h k hd).day (LegTwist.joinMap S.ref e f)
  (QSlot (S.X x) ps) (QSlot ((S.withB B).X y) qs)
  (QSlot ((S.withB C).X (x.reaxis e * y.reaxis f)) us)}

variable (desc : (S.stack e f h k hd x y).NatRel T (π _ _) (π _ _) (π _ _))
include rp rq ru desc

theorem stack_sky_left (i a hp hu) :
    T.NatRel T (TowerEnd.slot ps hp ((S.sky x).op i a)) (𝟙 _)
      (TowerEnd.slot us hu
        (((S.withB C).sky (x.reaxis e * y.reaxis f)).op (e i) a)) := by
  exact (S.beams_stack e f h k hd x y).1 rp rq ru desc i a hp hu

theorem stack_sky_right (j a hq hu) :
    T.NatRel T (𝟙 _) (TowerEnd.slot qs hq (((S.withB B).sky y).op j a))
      (TowerEnd.slot us hu
        (((S.withB C).sky (x.reaxis e * y.reaxis f)).op (f j) a)) := by
  exact fun a₀ b₀ =>
    (S.beams_stack e f h k hd x y).2 rq rp ru (D := T.flip)
      (fun y x => desc x y) j a hq hu b₀ a₀

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
