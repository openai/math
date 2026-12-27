module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Filament

/-!
# Window operators and the square stack

Here we give the statement for every descent to regular live slots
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


open QSlot

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)
variable {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))} {us : List (Cut (STw p K))}
variable (rp : Regular (S.X 1) ps) (rq : Regular ((S.withB B).X 1) qs)
  (ru : Regular ((S.withB C).X 1) us)
variable {T : Stack (S.tensor h k hd).day (LegTwist.joinMap S.ref e f)
  (QSlot (S.X 1) ps) (QSlot ((S.withB B).X 1) qs)
  (QSlot ((S.withB C).X 1) us)}

variable (desc : (S.square e f h k hd).NatRel T (π _ _) (π _ _) (π _ _))
include rp rq ru desc

theorem square_sky_left (i a hp hu) :
    T.NatRel T (TowerEnd.slot ps hp ((S.sky 1).op i a)) (𝟙 _)
      (TowerEnd.slot us hu
        (((S.withB C).sky 1).op (e i) a)) := by
  exact (S.beams_square e f h k hd).1 rp rq ru desc i a hp hu

theorem square_sky_right (j a hq hu) :
    T.NatRel T (𝟙 _) (TowerEnd.slot qs hq (((S.withB B).sky 1).op j a))
      (TowerEnd.slot us hu
        (((S.withB C).sky 1).op (f j) a)) := by
  exact fun a₀ b₀ =>
    (S.beams_square e f h k hd).2 rq rp ru (D := T.flip)
      (fun y x => desc x y) j a hq hu b₀ a₀

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
