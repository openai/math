module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Opposite additive category

Objects and morphisms definitionally unchanged, so `C.op.op` is definitionally `C`.
Warning: additional structures (e.g. concrete model `Abel`, elements, subobjects)
need NOT double-op back to themselves.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

def Ac.op (C : Ac) : Ac where
  Carrier := C.Carrier
  Hom X Y := C.Hom Y X
  group X Y := C.group Y X
  id := C.id
  seq f g := C.seq g f
  id_seq := C.seq_id
  seq_id := C.id_seq
  seq_assoc f g h := (C.seq_assoc h g f).symm
  add_seq f f' g := C.seq_add g f f'
  seq_add f g g' := C.add_seq g g' f
  zero := C.zero
  id_zero := C.id_zero
  plus := C.plus
  fst := C.inl
  snd := C.inr
  inl := C.fst
  inr := C.snd
  inl_fst := C.inl_fst
  inl_snd := C.inr_fst
  inr_fst := C.inl_snd
  inr_snd := C.inr_snd
  total := C.total

theorem Ac.op_op (C : Ac) : C.op.op = C := rfl

variable {C : Ac} {D : Ac}

def Ac.Obj.op (X : C) : C.op := X
def Ac.Obj.unop (X : C.op) : C := X

variable {X Y Z : C} {U V W : C.op}

def Mor.op (f : Mor X Y) : Mor Y.op X.op := f
def Mor.unop (f : Mor U V) : Mor V.unop U.unop := f

@[simp] theorem Ac.Obj.unop_op (X : C) : X.op.unop = X := rfl
@[simp] theorem Ac.Obj.op_unop (X : C.op) : X.unop.op = X := rfl

namespace Mor

@[simp] theorem unop_op (f : Mor X Y) : f.op.unop = f := rfl
@[simp] theorem op_unop (f : Mor U V) : f.unop.op = f := rfl

@[simp] theorem op_seq (f : Mor X Y) (g : Mor Y Z) :
    (f ≫ₐ g).op = g.op ≫ₐ f.op := rfl
@[simp] theorem unop_seq (f : Mor U V) (g : Mor V W) :
    (f ≫ₐ g).unop = g.unop ≫ₐ f.unop := rfl
@[simp] theorem op_aid (X : C) : (aid X).op = aid X.op := rfl
@[simp] theorem unop_aid (U : C.op) : (aid U).unop = aid U.unop := rfl

@[simp] theorem op_add (f g : Mor X Y) : (f + g).op = f.op + g.op := rfl
@[simp] theorem unop_add (f g : Mor U V) : (f + g).unop = f.unop + g.unop := rfl
@[simp] theorem op_zero (X Y : C) : (0 : Mor X Y).op = 0 := rfl
@[simp] theorem unop_zero (U V : C.op) : (0 : Mor U V).unop = 0 := rfl

end Mor

def IsoA.op (e : IsoA X Y) : IsoA Y.op X.op :=
  ⟨e.hom.op, e.inv.op, e.inv_hom, e.hom_inv⟩

def IsoA.unop (e : IsoA U V) : IsoA V.unop U.unop :=
  ⟨e.hom.unop, e.inv.unop, e.inv_hom, e.hom_inv⟩

def AF.op (F : AF C D) : AF C.op D.op where
  obj X := (F X.unop).op
  map f := (F.map f.unop).op
  map_aid X := F.map_aid X.unop
  map_seq f g := F.map_seq g.unop f.unop
  map_add f g := F.map_add f.unop g.unop

def AF.unop (F : AF C.op D.op) : AF C D := F.op

def AT.op {F G : AF C D} (α : AT F G) : AT G.op F.op :=
  ⟨fun X => (α.app X.unop).op, fun f => (α.natural f.unop).symm⟩

def AI.op {F G : AF C D} (α : AI F G) : AI G.op F.op :=
  ⟨fun X => (α.app X.unop).op, fun f => (α.natural f.unop).symm⟩

end OAI.NumberTheory.Langlands
