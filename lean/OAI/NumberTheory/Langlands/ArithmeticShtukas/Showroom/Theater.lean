module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.LengthRanked

/-! # Display theater -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]

namespace Stage

variable {B : Cloud} [B.Central]

structure Bright (R : Stage B) : Prop where
  full : R.Full
  replica {d} (hd : 0 < d) {X} (p : Sb (B.W.eval d X))
    {m n} (h : Disjoint (B.S.act m ⊤) (B.S.act n ⊤)) :
    ∃ u, dist p (R.door.cut hd u) ≤ dist (B.R.moveSb m p) (B.R.moveSb n p)

end Stage

open Display

variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}

/-- Strict projection. -/
@[instance_reducible] def passT (B : Cloud) (U : UFrame I) (i : I) :
    TFun (U.Spool fun _ => B) B.N where
  toAF := U.pass (fun _ => B) i
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
structure Scene (Rig : Display.Rig S a (U : UFrame I)) (R : Stage B) where
  act : Stage Rig.actor
  ends : Stage (U.brew fun _ => B)
  double : Frame act R (U.prod a.g) (fun i => passT B U i.1)
  single : Frame ends R U (passT B U)
  single_pair {d} (hd : 0 < d) {X} (p : Raw R (passT B U) d X) :
    ends.door.Pair hd (single.stitch p)
      (U.bsub _ d X (fun i => R.door.cut hd (p i)))
  double_pair {d} (hd : 0 < d) {X : Rig.actor.N}
      (p : Raw R (fun i : I × D.Pt => passT B U i.1) d X) (q) :
    act.door.Pair hd (double.stitch p) q ↔ Rig.ambient.sub q =
      U.bsub _ d (Rig.ambient.F X)
        (fun i => a.g.bsub _ d (a.g.bconst B (passT B U i X))
          (fun z => R.door.cut hd (p (i,z))))

structure Theater (L : Slide S a) (R : Stage B) where
  bright : R.Bright
  scene {I : Type} (U : UFrame I) [U.CI] : Scene (L.rig U) R

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
