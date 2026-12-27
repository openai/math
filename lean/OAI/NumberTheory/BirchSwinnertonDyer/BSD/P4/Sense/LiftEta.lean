module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaFixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Zoom

/-! Compatibility of lifts with window actions and étale coordinates. -/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open LegTwist

variable {S} {d : SBase p I} {f : Sat S.mat S.mat d}
variable {x y : Wrd I}

theorem Lifts.respects {g} (h : S.Lifts x f g)
    (hf : S.scalar.Respects S.scalar f) : (S.sky x).Respects (S.sky x) g := by
  rw [Skylight.respects_iff_eval]
  intro r i y t
  refine S.zoom_ext x (Obj.eval r) i fun l => ?_
  have hl : l + (plain d).leg = l := add_zero _
  rw [S.zoom_sat _ _ g hl, S.zoom_act, S.zoom_act, S.zoom_sat _ _ g hl]
  exact ((h l).respects hf).test _ i y _

variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I S.per s}

private theorem focus_pull (η : Splice (S.sky x) (S.sky y) B)
    (r : Obj S.P ⥤ AddCommGrpCat) (l k hk a v) :
    S.focus x r l (testMap (η.out k hk a) r v) =
      testMap ((η.pull (LegTwist.slice l) S.unet).out k hk a) r (S.focus y r l v) :=
  Patch.zoom_map r (LegTwist.slice l) (LegTwist.slice l) _ _
    (fun t => (S.unet.add_cost (LegTwist.slice l) k t).symm)
    (fun _ => rfl) v


theorem chord_of_slice (η : Splice (S.sky x) (S.sky y) B)
    {g : Sat (S.X x) (S.X x) (plain d)}
    {h : Sat (S.X y) (S.X y) (plain d)}
    (hs : ∀ l, (η.pull (LegTwist.slice l) S.unet).Chord
      (η.pull (LegTwist.slice l) S.unet) (S.onSlice l g) (S.onSlice l h)) :
    η.Chord η g h := by
  intro k hk a
  refine sq_of_testMap fun r v => (S.focus_bijective x (Obj.eval r)).1 (funext fun l => ?_)
  dsimp only
  have hl : l + (plain d).leg = l := add_zero _
  rw [focus_pull, S.focus_sat _ h hl, S.focus_sat _ g hl, focus_pull]
  exact (hs l k hk a).testMap_apply _ _

theorem Lifts.eta {g h} (hx : S.Lifts x f h) (ho : S.Lifts 1 f g) :
    (S.eta x).Chord (S.eta x) g h :=
  chord_of_slice _ fun l =>
    (S.stitch_eta_fixed x l).chord (S.stitch_eta_fixed x l) (ho l) (hx l)

theorem Lifts.attach {g h} (hz : S.Lifts (x*y) f h) (hy : S.Lifts y f g) :
    (S.attach x y).Chord (S.attach x y) g h :=
  chord_of_slice _ fun l =>
    (S.stitch_attach_fixed x y l).chord (S.stitch_attach_fixed x y l) (hy l) (hz l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
