module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot.Spotlight

/-!
# Walking one step on slots

Leg formulas, single source **slot cut**, using positive slot
coordinates even though leg wiring the section system.

Thus caution variance:
* underlying leg: acts on cuts in section variance, between two
  viewers; section cut carried in over one slot.
* both source/target slot cuts here are written in positive
  variance. target actual: *physical* slot (given Root and Burst).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac WindowOp
open LatticeModifications Couture WireSys

section
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {Ω : Store.{0}} {book : ChartBook Ω} {K : PackOn book B.N}
    {g : Foundry B S} {Y Z : WireSys B.N} [Reamp.{0}]

/-- Rank to rank. Entire slot carried over; slot cut itself specializes. -/
theorem march (h : Hallway K.op g) (a : RankDress Y.op K.op) (b : RankDress Z.op K.op)
    (p : Y.Spec Z) (i) {X} (x : Y.pred (K.bat i ⊗ₒ X)) :
    ((h.look b).leg a p).sp (X := X.op) (a.direct.close i (Y.toOp _ x)) =
      b.direct.close i (Z.toOp _ (p.sp x)) := by
  refine (Amplifier.liftSpec_close ..).trans ?_
  exact congrArg (b.direct.close i) (p.op_sp x)

end

namespace Spot

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Low Place
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (r : W.origin p e)

attribute [local instance] Podium.minusQ Vestibule.center

variable (b : (W.venue p e).R.Back) (V : r.D.Burst)
variable (j : LampHouse.Route V r.l) [Reamp.{0}]

set_option backward.isDefEq.respectTransparency.types false in
/-- Rank to actual. Specialize the positive slot cut, reduce at
width, put this on the slot via the route (thus the adapter iso);
this is literally the viewer-leg result. -/
theorem step {Y : WireSys W.bg.N} (a : RankDress Y.op W.M)
    (f : Y.Spec (W.act p e).outpost.sys) (w : ℝ)
    (i) {X} (x : Y.pred (W.M0.bat i ⊗ₒ X)) :
    ((W.poster p e w).leg a f).sp (X := X.op) (a.direct.close i (Y.toOp _ x)) =
      let d := Cloud.normalize w
      let s := (Low.port (W.venue p e).R.F d.property).sys
      let q := s.map (Amplifier.adapter j.move i X).inv (genRed d (f.sp x))
      ((film r b V).amp d).close (X := (W.venue p e).wire X.op) (j.slot i) q.op := by
  let d := Cloud.normalize w
  let k := W.windowIssuer p e
  let t := entrance r b V j k d
  refine (congrArg (fun l =>
    (a.direct_full.liftSpec (k.shine l d).amp
      ((k.shine l d).step.comp f.op)).sp (X := X.op)
      (a.direct.close i (Y.toOp _ x))) r.knob.symm).trans ?_
  refine (t.leg a.direct_full f.op i (Y.toOp _ x)).trans ?_
  rw [f.op_sp]
  let f0 : (W.venue p e).R.Full := (W.brightAll p e).full
  let L := house r.D r.fit f0 b
  have reads : t.reads.sp ((W.act p e).outpost.sys.toOp _ (f.sp x)) =
      (genRed d (f.sp x)).op := L.reads_toOp V j r.fit f0 k d _
  erw [reads]
  exact congrArg (((film r b V).amp d).close (j.slot i))
    (L.plate_adapt V j d i (X := X) _)

end Spot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
