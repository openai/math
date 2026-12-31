module

public import OAI.CategoryTheory.Langlands.AbelContra
public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Contravariant functors and opposites
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {C : Ac} {D : Ac}

namespace Contra

variable (F : Contra C D)

@[instance_reducible]
def fromOp : AF C.op D where
  obj X := F X.unop
  map f := F.map f.unop
  map_aid := by simp
  map_seq := by simp
  map_add := by simp

@[instance_reducible]
def toOp : AF C D.op where
  obj X := (F X).op
  map f := (F.map f).op
  map_aid := by simp
  map_seq := by simp
  map_add := by simp

@[instance_reducible]
def ofFromOp (F : AF C.op D) : Contra C D where
  obj X := F X.op
  map f := F.map f.op
  map_aid := by simp
  map_seq := by simp
  map_add := by simp

@[instance_reducible]
def ofToOp (F : AF C D.op) : Contra C D where
  obj X := (F X).unop
  map f := (F.map f).unop
  map_aid := by simp
  map_seq := by simp
  map_add := by simp

end Contra

def AntiUnit.ai {f : Contra C D} {g : Contra D C} (u : AntiUnit f g) :
    AI (AF.id C) (f.seq g) := ⟨u.app, u.natural⟩

namespace AntiEquivA

variable (e : AntiEquivA C D)

@[instance_reducible]
def toOp : EquivA C D.op :=
  ⟨e.f.toOp, e.g.fromOp, e.fg.ai, e.gf.ai.op, e.tri⟩

@[instance_reducible]
def fromOp : EquivA C.op D := e.symm.toOp.symm

@[simp] theorem fromOp_functor : e.fromOp.functor = e.f.fromOp := rfl
@[simp] theorem fromOp_inverse : e.fromOp.inverse = e.g.toOp := rfl
@[simp] theorem toOp_functor : e.toOp.functor = e.f.toOp := rfl
@[simp] theorem toOp_inverse : e.toOp.inverse = e.g.fromOp := rfl

@[instance_reducible]
def ofToOp (e : EquivA C D.op) : AntiEquivA C D where
  f := .ofToOp e.functor
  g := .ofFromOp e.inverse
  fg := ⟨e.unit.app, e.unit.natural⟩
  gf := ⟨fun Y => (e.counit.app Y.op).unop, fun f => (e.counit.natural f.op).symm⟩
  tri := e.triangle
  cotri Y := e.triangle' Y.op

@[instance_reducible]
def ofFromOp (e : EquivA C.op D) : AntiEquivA C D :=
  (ofToOp e.symm).symm

@[simp] theorem ofToOp_toOp : ofToOp e.toOp = e := rfl
@[simp] theorem ofFromOp_fromOp : ofFromOp e.fromOp = e := rfl
@[simp] theorem toOp_ofToOp (e : EquivA C D.op) : (ofToOp e).toOp = e := rfl
@[simp] theorem fromOp_ofFromOp (e : EquivA C.op D) : (ofFromOp e).fromOp = e := rfl

end AntiEquivA

end OAI.CategoryTheory.Langlands
