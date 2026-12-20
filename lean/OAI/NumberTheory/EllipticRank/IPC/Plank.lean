module

public import OAI.NumberTheory.EllipticRank.IPC.Split
public import OAI.NumberTheory.EllipticRank.IPC.Diagonal
public import OAI.NumberTheory.EllipticRank.IPC.Slide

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

variable {T : D.Stage} {α β : Shape P.g} {f : E.Seat D.machine.fuel}

lemma Safe.wire_equiv (R : D.Ready) (g : T.Safe) (m : f.root ∉ T.τ.roots)
    {x y : E.Ω → α.Label} (ty : D.machine.Typed _ x)
    (lx : T.τ.Live T.foot x) (ly : T.τ.Live T.foot y)
    (u : α.Hom β) (ι : Function.Injective u) :
    T.wireAt f x y ≤ T.wireAt f (I := β)
      (fun w r => u (x w r)) (fun w r => u (y w r)) := by
  let U (z : α.Label) : β.Label := fun r => u (z r)
  let Z := y - D.machine.T f α x
  have z : Mist (U ∘ Z) (U ∘ y - D.machine.T f β (U ∘ x)) := by
    have e : U ∘ Z = U ∘ y - U ∘ D.machine.T f α x :=
      funext fun _ => funext fun _ => map_sub u _ _
    rw [e]; exact (Mist.refl _).sub (R.T_map f ty u).symm
  have L := Live.map (burn_live R (f := f) ty ly lx) U
  refine le_trans ?_ (z.H (g.burn m) L
    (burn_live R (R.works.typed_map ty u) (Live.map ly U) (Live.map lx U))).le
  exact (g.burn m).H_mono L (fun _ _ e => funext fun r => ι (congrFun e r))

variable (a : Bundle P.W α) (nh : a.l.All fun t => t.stamp.hero = false)
include nh

lemma Sound.bundle (R : D.Ready) (g : T.Sound) (x y : D.Draw a.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box)
    (m : f.root ∉ T.τ.roots) :
    T.wireAt f (y.beam a) (x.beam a) ≤ wr a + we a := by
  have ty := y.typed_beam a R g.toSafe my
  have lx := x.live_beam a mx
  have ly := y.live_beam a my
  let U (z : α.Label) : (a.l.bundle P.W).Label := fun r => a.coords (z r)
  refine (g.toSafe.wire_equiv R m ty ly lx a.coords.toLinearMap a.coords.injective).trans
    ((g.toSafe.wire_pi R m (R.works.typed_map ty a.coords.toLinearMap)
      (Live.map ly U) (Live.map lx U)).trans ?_)
  rw [wr,we,SlotList.total,SlotList.total,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e (z : D.Draw a.slots) :
      cell (fun w r => a.coords.toLinearMap (z.beam a w r)) i = z.sig i :=
    funext fun w => funext fun r => z.beam_coord a i w r
  rw [e,show cell (U ∘ x.beam a) i = _ from e x]
  exact g.absorb (nh i) (mx (x.mem i)) (my (y.mem i))
    (fun h => Finset.disjoint_left.mp d (x.mem i) ((show y.atTicket i = x.atTicket i from h.symm) ▸ y.mem i)) f m

lemma Sound.bundle_diag (R : D.Ready) (g : T.Sound) (v : α.vol ≤ P.s.M)
    (x y z : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (mz : z.box ⊆ T.box)
    (dx : Disjoint x.box z.box) (dy : Disjoint y.box z.box) :
    T.τ.H T.foot (x.beam a - y.beam a) ≤ wr a + 3 * we a + 7 * P.s.fee α.vol := by
  have j := z.slide_good a g.toSafe mz 0
  refine (j.H_frame g.good
    (Live.map₂ (x.live_beam a mx) (y.live_beam a my) (· - ·))
    (.le (z.reset a mz))).trans ?_
  refine (R.triangle (by pay [v])
    (x.typed_beam a R g.toSafe mx) (y.typed_beam a R g.toSafe my) j
    (T.base_stamp _) rfl (.le (x.at_side a mx dx)) (.le (y.at_side a my dy)) T.fuel_fresh).trans ?_
  have B (u : D.Draw a.slots) (mu : u.box ⊆ T.box) (d : Disjoint u.box z.box) :
      (T.Fueled T.fuel).H (T.base z.box + tap (z.beam a) + tap T.fuel.sym)
        (z.beam a - D.machine.T T.fuel _ (u.beam a)) ≤ wr a + we a := by
    refine le_trans ?_ (g.bundle a nh R z u mz mu d.symm T.fuel_fresh)
    apply (g.toSafe.burn T.fuel_fresh).H_frame (T.fuel.add_good j T.fuel_fresh _)
    · exact (burn_live R (u.typed_beam a R g.toSafe mu)

        (z.live_beam a mz) (u.live_beam a mu)).up (add_le_add (z.reset a mz) le_rfl)
    · exact .le (add_le_add (Test.both (T.base_le _) (z.at_zero a mz)) le_rfl)
  refine (add_le_add (add_le_add (add_le_add (B _ mx dx) (B _ my dy))
    (z.slide_price a g mz (by norm_num))) le_rfl).trans ?_
  exact le_of_eq (by ring)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
