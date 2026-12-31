module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor
public import OAI.NumberTheory.Langlands.TensorPP.PortPP

/-!
# Port action on arithmetic registers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs

open GaloisReciprocity
open scoped Ac SG

variable {Γ : SG} {R : Arith} (r : Regs Γ R)

/-- Passive tile (neutral register bundle). -/
abbrev tile (A : Γ) : R.Bundle :=
  (r.row A).bdl

theorem rank_tile (A : Γ) : (r.tile A).rank = 1 := r.dim A

/-- Register functor, targeting the bundle category. -/
@[instance_reducible] def bus : SGFun Γ R.B.core where
  obj A := (r.row A).obj
  map f := (r.iso f).toIsoA
  map_id A := congrArg Row.Iso.toIsoA (r.map_id A)
  map_seq f g := congrArg Row.Iso.toIsoA (r.map_seq f g)
  mul A B := (r.mulIso A B).toIsoA
  unit := r.unitIso.toIsoA
  mul_nat f g := congrArg Row.Iso.toIsoA (r.mul_nat f g)
  assoc A B C := congrArg Row.Iso.toIsoA (r.assoc A B C)
  braid A B := congrArg Row.Iso.toIsoA (r.braid A B)
  lunit A := congrArg Row.Iso.toIsoA (r.lunit A)
  runit A := congrArg Row.Iso.toIsoA (r.runit A)

variable (r : Regs finiteKit.groupoid R) {A B C : Alphabet}

/-- Port action on generic cuts. -/
def pass (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : (r.tile A).Cut → (r.tile B).Cut :=
  R.genTensor.port (p.bind r.bus)

@[simp] theorem pass_refl (x : (r.tile A).Cut) : r.pass (.refl A) x = x := by
  rw [pass, Port.bind_refl]
  exact R.genTensor.port_refl x

theorem pass_trans (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C) (x) :
    r.pass (p.trans q) x = r.pass q (r.pass p x) := by
  rw [pass, Port.bind_trans]
  exact R.genTensor.port_trans _ _ x

@[simp] theorem pass_top (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.pass p ⊤ = ⊤ :=
  R.genTensor.port_top (p.bind r.bus)

@[simp] theorem pass_bot (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.pass p ⊥ = ⊥ :=
  R.genTensor.port_bot (p.bind r.bus)

@[simp] theorem pass_sup (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.pass p (x ⊔ y) = r.pass p x ⊔ r.pass p y :=
  R.genTensor.port_sup (p.bind r.bus) x y

@[simp] theorem pass_inf (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.pass p (x ⊓ y) = r.pass p x ⊓ r.pass p y :=
  R.genTensor.port_inf (p.bind r.bus) x y

theorem pass_gate (f : A.Gate B) (x) :
    r.pass f.port x = (r.iso f).bdlGen.hom.push x := by
  rw [pass, Port.bind_gate]
  exact R.genTensor.port_ofIso _ x

theorem pass_left (B : Alphabet) (x) :
    r.pass (.left A B) x =
      (r.mulIso A B).bdlGen.hom.push (Sb.tensor x ⊤) := by
  erw [pass, Port.bind_left, TensorPP.port_mk,
    Arith.genTensor_cyl, Sb.tensor_top]
  rfl

theorem pass_right (A : Alphabet) (x) :
    r.pass (.right A B) x =
      (r.mulIso A B).bdlGen.hom.push (Sb.tensor ⊤ x) := by
  erw [pass, Port.bind_right, TensorPP.port_mk]
  erw [show IsoA.hom (GA.braid _ _ ≫₉ r.bus.mul A B) =
      (tBraid _ _).hom ≫ₐ IsoA.hom (r.bus.mul A B) from rfl,
    PP.map_seq, ← TensorPP.lcyl, Arith.genTensor_lcyl, Sb.top_tensor]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
