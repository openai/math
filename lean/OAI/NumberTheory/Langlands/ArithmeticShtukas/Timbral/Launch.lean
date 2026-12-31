module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Instrument
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Air.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flyer
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Off by air
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
open Showroom Lander Mirror Air Air.Beam

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid) (u : m.Polished)
variable (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)
variable [QLinear B.N]
variable (d : SpanW)

attribute [local instance] Podium.minusQ

def unship (i : c.J) :
    TI ((t.root a c).emb.op.seq (receive m.A c.V i)) m.wire where
  app _ := .refl _
  natural f := (Mor.seq_aid (m.wire.map f)).trans (Mor.aid_seq _).symm
  mul X Y := by
    simp only [IsoA.refl_hom]
    erw [Mor.seq_aid, tMap_aid, Mor.aid_seq]
    change m.A.op.intoCenter.F.map (aid _) ≫ₐ
        m.A.op.intoCenter.F.map (aid _ ≫ₐ (m.emb.op.mul X Y).hom) =
      aid _ ≫ₐ m.A.op.intoCenter.F.map (m.emb.op.mul X Y).hom
    erw [Mor.aid_seq, AF.map_aid]
  unit := by
    simp only [IsoA.refl_hom]
    erw [Mor.seq_aid]
    change m.A.op.intoCenter.F.map (aid _) ≫ₐ
        m.A.op.intoCenter.F.map (aid _ ≫ₐ m.emb.op.unit.hom) =
      aid _ ≫ₐ m.A.op.intoCenter.F.map m.emb.op.unit.hom
    erw [Mor.aid_seq, AF.map_aid]


theorem launch [RoundKit] (sep : Display.Separable a t.pod)
    (rent : m.toPodium.Rent) (loom : (m.window u.back).General) :
    t.CanFly v u a c z d := by
  let := (t.root a c).minusQ
  let g := EndGear u d
  let A := (t.root a c).A.op
  let D := t.homeport v a c z d
  let p := t.post v a c z
  let r := t.radar v a c z
  let b : r.BroadcastTo d c.V (fun _ => g) (receive m.A c.V) :=
    beam p.toShuttle d.property
  have ok : Radar.Receptive b :=
    fun q h => heard p.toShuttle d.property _ (p.wash.free h)
  let R := Radar.round ok
  let j : Bridge (A := fun _ : c.J => g) D (incl A) (receive m.A c.V)
      (t.root a c).wire (fun _ => m.wire) := {
    wire := (t.root a c).emb.op
    src := TI.refl _
    tgt := t.unship a c
    ink := fun _ => ⟨D.ink.id _, D.ink.id _⟩
  }
  have sat : Lander.Saturated c.V (fun _ => g) := by
    have h := loom.loom c.V (fun _ => d.1)
    change Lander.Saturated _ (fun _ => EndGear u (Cloud.normalize d.1)) at h
    rw [Cloud.normalize_pos d.property] at h
    exact h
  obtain ⟨P,hP⟩ := RoundKit.law R j sat
  refine ⟨D, t.home_ready v a c z d rent sep, P, ?_⟩
  intro X Y f

  let pal := (t.fromSocket a c d).palet
  let l := pal.comap f ⊥
  obtain ⟨q,hq⟩ := P.views X l
  refine ⟨q,hq,?_⟩
  have eq := (hP X l q (D.comap f (D.bot Y))).mp hq
  have left : (skin A d).take (pal.map (j.src.app X).inv l) =
      (((t.root a c).listen d).map f).ker := by
    exact (congrArg (skin A d).take (pal.map_aid l)).trans ((take A d l).trans
      ((congrArg (A.widen d).sb (Mor.pull_bot (pal.ev.map f))).trans
        ((t.root a c).widen_ker d f)))
  have right :
      b.cls (X := j.wire X) (fun i => g.c.map ((j.tgt i).app X).inv (q i)) =
        t.reach u a c d q :=
    congrArg (b.cls (X := j.wire X)) (funext fun i => g.c.map_aid (q i))
  exact (congrArg (r.s.sp (X := j.wire X)) left.symm).trans (eq.trans right)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
