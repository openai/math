module

public import OAI.NumberTheory.EllipticRank.IPC.Plank
public import OAI.NumberTheory.EllipticRank.IPC.DPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {T : D.Stage} {K I : Shape P.g} (a : Bundle P.W (K.prod I))
  (nh : a.l.All fun t => t.stamp.hero = false)
include nh

lemma Sound.shadow (R : D.Ready) (g : T.Sound) (v : (K.prod I).vol ≤ P.s.M)
    (x y z : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (mz : z.box ⊆ T.box)
    (dx : Disjoint x.box z.box) (dy : Disjoint y.box z.box)
    (d : Disjoint x.box y.box) :
    T.τ.H T.foot (right (x.beam a) - right (y.beam a)) ≤
      T.τ.H T.foot (right (x.beam a)) + 4 * we a + 7 * P.s.fee (K.prod I).vol := by
  refine (dpi (T.base_stamp _) g.good
    (by rw [foot_stamp]; exact Test.both (T.base_le _) (x.at_zero a mx))
    (by rw [foot_stamp]; exact x.reset a mx)
    (x.light_good a g.toSafe mx _ _).bid (.le (y.at_side a my d.symm))).trans ?_
  refine (add_le_add (g.bundle_diag a nh R v x y z mx my mz dx dy) (x.light_price a g mx)).trans ?_
  exact le_of_eq (by ring)

lemma Sound.image (R : D.Ready) (g : T.Sound)
    (x y : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box)
    (d : Disjoint x.box y.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    T.wireAt f (right (y.beam a)) (right (x.beam a)) ≤
      T.τ.H T.foot (right (x.beam a)) + 2 * we a := by
  have j := g.toSafe.burn m
  have lx := x.live_beam a mx
  have ly := y.live_beam a my
  have ty := y.typed_beam a R g.toSafe my
  refine le_trans ((Mist.sub (Mist.refl _) (R.T_right f ty)).H j
    (burn_live R (typed_right R ty) (live_right lx) (live_right ly))
    (live_right (burn_live R ty lx ly))).le ?_
  have k := x.light_good a g.toSafe mx (-1) 0
  have b := (f.add_good k m 0).bid
  rw [f.add_p k m,zero_mul,add_zero] at b
  rw [add_right_comm _ (tap (right _)) (tap f.sym),
      add_right_comm _ (tap _ (-1)) (tap f.sym)] at b
  refine (dpi (by simp) j (by
    rw [burner_stamp,add_right_comm]
    exact add_le_add (Test.both (T.base_le _) (x.at_zero a mx)) le_rfl) (by
    rw [burner_stamp,add_right_comm]
    exact add_le_add (x.reset a mx) le_rfl) b
    ((R.works.known _ _ _ ty _).up (add_le_add (y.at_side a my d.symm) le_rfl))).trans ?_

  refine (add_le_add (g.bundle a nh R x y mx my d m) (x.light_price a g mx)).trans ?_
  exact le_of_eq (by ring)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
