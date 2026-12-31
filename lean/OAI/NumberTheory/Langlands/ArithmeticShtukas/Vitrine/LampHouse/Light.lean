module
import OAI.NumberTheory.Langlands.Low.Opposite

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.AF.AFGraph

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film
public import OAI.NumberTheory.Langlands.CloudTurn
public import OAI.NumberTheory.Langlands.Low.Dock.Burst
public import OAI.NumberTheory.Langlands.DoorCenter
public import OAI.NumberTheory.Langlands.LowFlip
public import OAI.NumberTheory.Langlands.Low.Door.Spec
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Plate of the opposite actor
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications
open scoped WindowOp
open WireSys Low

variable [Wires.ExtensionKit.{0,0}]
  {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [StarTensor C] [WindowTensor C]
  {F : TFun A.N (FB C)}

set_option backward.isDefEq.respectTransparency.types false in
/-- A positive dock and an opposite door on the literal flipped
wires, paired. We derive a physical plate for the negative armor,
over its entire passive center. -/
structure LampHouse (D : Dock A F) where
  door : Door A.op (Low.flip F)
  pair {d} (hd : 0 < d) {X : A.N} (p : Sb (win d (F X))) :
    door.Pair hd (X := X.op) p.op (D.cut hd p).op

namespace LampHouse

variable {D : Dock A F} (L : LampHouse D)

variable [QLinear A.op.C]

abbrev gear : TFun A.op.armor.B.N (FB C.op) := L.door.recenter
abbrev gate := L.door.center

theorem on {d} (hd : 0 < d) {X} (p : Sb (win d (L.gear X))) :
    L.gate.On hd p := by
  let Y : A.N := (A.op.decenter X : A.N.op).unop
  let q : Sb (win d (F Y)) := Sb.unop p
  use (D.cut hd q).op
  exact (show q.op = p from Sb.op_unop _) ▸
    (show L.gate.Pair hd (X := X) q.op _ from L.pair hd q)

variable (d : Width)

abbrev lens := Low.port L.gear d.property

def bulb : (L.lens d).Emb (A.op.armor.port d) :=
  ((A.op.widen d).symm (A.op.widen_surjective d)).comp <|
    (L.gate.openEmb d.property).comp <|
      (L.gate.sub d.property).lift (.id _) (fun _ => L.on d.property _)

theorem widen {X} (p : (L.lens d).sys.pred X) :
    (A.op.widen d).sb ((L.bulb d).sb p) = L.gate.cut d.property p :=
  (A.op.widen d).sb_symm (A.op.widen_surjective d) _

theorem widen_turn {X : A.N} (p : Sb (A.W.eval d X)) :
    (A.op.widen d).sb (A.turnCut d p) = p.op :=
  A.armorCompare_turnCut d p

theorem bulb_op {X : A.N} (p : Sb (win d (F X))) :
    (L.bulb d).sb (X := A.op.armorInner.incl X.op) p.op = A.turnCut d (D.cut d.property p) := by
  apply (A.op.widen d).sb_injective
  erw [widen_turn, widen]
  exact (show L.gate.Pair d.property (X := A.op.armorInner.incl X.op) p.op _ from L.pair _ _).cut

variable (A) in
def shutter :
    (A.R.port d.property).sys.op.Emb
      ((A.op.armor.port d).pull A.op.armorInner.incl).sys :=
  ((A.op.armorCompare d).symm (A.op.armorCompare_surjective d)).comp (A.turnRaw d)

set_option backward.isDefEq.respectTransparency.types false in
theorem shutter_toOp {X} (p : (A.R.port d.property).sys.pred X) :
    shutter A d ((A.R.port d.property).sys.toOp _ p) = A.turnCut d p := rfl

/-- Turn on physical passive cuts. -/
def rotate :
    (Low.port F d.property).sys.op.Emb ((L.lens d).pull A.op.armorInner.incl).sys :=
  ((shutter A d).comp (D.link d.property).e.op).liftThrough
    (Emb.pull (L.bulb d) A.op.armorInner.incl) (by
      intro X x hx
      obtain ⟨p,rfl⟩ := Emb.mem_range.mp hx
      exact Emb.mem_range.mpr ⟨_, L.bulb_op d _⟩)

set_option backward.isDefEq.respectTransparency.types false in
theorem rotate_toOp {X} (p : Sb (win d (F X))) :
    L.rotate d ((Low.port F d.property).sys.toOp X p) = p.op := by
  apply (Emb.pull (L.bulb d) A.op.armorInner.incl).injective
  erw [rotate, Emb.app_liftThrough]
  exact (L.bulb_op d _).symm

theorem rotate_surj : (L.rotate d).Surjective := by
  intro X p
  exact ⟨_, (L.rotate_toOp d _).trans (Sb.op_unop _)⟩

theorem bulb_tau (s : ℝ) (X : A.op.armor.B.N) :
    (L.bulb d).map (X := X) (tau s _) =
      (A.op.scalar d s).app ((A.op.armor.eye d).eval X) := by
  apply (A.op.widen d).map_faithful
  apply (A.op.wideSocket d).eye.eval.graphSb_inj.mp
  rw [← Porthole.Emb.graph, ← Porthole.Emb.graph, widen]
  rw [A.op.widen_map]
  exact (L.gate.tau_graph d.property s X).cut

theorem tick (s : ℝ) (X : A.op.armor.B.N) :
    (Low.eval L.gear d).map (A.op.tick s X) = tau s _ := by
  apply (L.bulb d).map_faithful
  rw [bulb_tau, ← A.op.eval_tick]
  exact (L.bulb d).hom.mapWire_map _

theorem seq_gear : A.op.armorInner.incl.seq L.gear = Low.flip F :=
  L.door.seq_recenter

theorem full : L.gear.Full := by
  have h : (A.op.armorInner.incl.seq L.gear).Full := by
    rw [seq_gear]
    exact Low.flip_full _ D.full
  intro X Y
  obtain ⟨X,rfl⟩ := A.op.armorInner.bij.2 X
  obtain ⟨Y,rfl⟩ := A.op.armorInner.bij.2 Y
  intro f
  obtain ⟨g,hg⟩ := h (X := X) (Y := Y) f
  exact ⟨_,hg⟩

theorem faithful : L.gear.Faithful := by
  intro X Y f g h
  refine A.op.armor.joint (fun d => ?_)
  have m := (L.bulb d).hom
  rw [← m.mapWire_map f, ← m.mapWire_map g]
  exact congrArg _ (congrArg (win (Subtype.val d)).map h)

end LampHouse

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
