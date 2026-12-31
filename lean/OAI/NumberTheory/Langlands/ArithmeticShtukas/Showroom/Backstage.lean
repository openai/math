module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back
import OAI.NumberTheory.Langlands.Low.Door.Basic

/-!
# Backstage

The theater admits opposite doors and frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D} {U : UFrame I}
  {Dpy : Rig S a U} {L : Slide S a} {R : Stage B}

structure Scene.Back (T : Scene Dpy R) : Prop where
  raw : R.Back
  act : T.act.Back
  ends : T.ends.Back
  single : T.single.Back ends raw
  double : T.double.Back act raw

structure Theater.Back (T : Theater L R) : Prop where
  raw : R.Back
  scene {I : Type} (U : UFrame I) [U.CI] : (T.scene U).Back

namespace Scene.Back

variable {T : Scene Dpy R} (k : T.Back)

lemma single_pair {d} (hd : 0 < d) {X : (U.brew fun _ => B).N}
    (p : Raw k.raw.minus (fun i => (passT B U i).op) d X.op)
    (q : U.RawCut (fun _ => B) d X)
    (h : ∀ i, k.raw.minus.door.Pair hd (p i) (q i).op) :
    k.ends.minus.door.Pair hd (k.single.minus.stitch p) (U.bsub _ d X q).op := by
  let r : Raw R (passT B U) d X := fun i => Sb.unop (p i)
  have e : p = fun i => (r i).op := funext fun i => (Sb.op_unop _).symm
  rw [e] at h
  rw [e,k.single.stitch,k.ends.pair]
  have g : (fun i => R.door.cut hd (r i)) = q :=
    funext fun i => ((k.raw.pair hd (r i) _).mp (h i)).cut
  rw [← g]
  exact T.single_pair hd _

lemma double_pair {d} (hd : 0 < d) {X : Dpy.actor.N}
    (p : Raw k.raw.minus (fun i : I × D.Pt => (passT B U i.1).op) d X.op)
    (q : ∀ i, a.g.RawCut (fun _ => B) d (a.g.bconst B (passT B U i X)))
    (h : ∀ i z, k.raw.minus.door.Pair hd (p (i,z)) (q i z).op) (s) :
    k.act.minus.door.Pair hd (k.double.minus.stitch p) s.op ↔
      Dpy.ambient.sub s =
        U.bsub _ d (Dpy.ambient.F X) (fun i => a.g.bsub _ d _ (q i)) := by
  let r : Raw R (fun i : I × D.Pt => passT B U i.1) d X := fun i => Sb.unop (p i)
  have e : p = fun i => (r i).op := funext fun i => (Sb.op_unop _).symm
  rw [e] at h
  rw [e,k.double.stitch,k.act.pair,T.double_pair]
  have g i : (fun z => R.door.cut hd (r (i,z))) = q i :=
    funext fun z => ((k.raw.pair hd _ _).mp (h i z)).cut
  simp only [g]
  rfl

end Scene.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
