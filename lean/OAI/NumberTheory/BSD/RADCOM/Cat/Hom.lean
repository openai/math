module
public import Mathlib.Algebra.Ring.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr

/-!
# Bundled sheet morphisms

Typed wrapper used for additive groups and endomorphism rings.
Generally we project `.arr` for calculations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} {W X Y Z : C.Ob}

structure Hom (X Y : C.Ob) where
  arr : C.Arr
  on : arr :ₒ X ⟶ Y

abbrev End (X : C.Ob) := X.Hom X

namespace Hom

variable {f g : X.Hom Y}

@[ext (iff := false)] theorem ext (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem arr_injective : Function.Injective (Hom.arr : X.Hom Y → _) :=
  fun _ _ => ext

@[simp] theorem src_arr (f : X.Hom Y) : f.arr.src = X := f.on.src
@[simp] theorem tgt_arr (f : X.Hom Y) : f.arr.tgt = Y := f.on.tgt

theorem par (f g : X.Hom Y) : f.arr.Par g.arr := f.on.par g.on

def comp (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z :=
  ⟨g.arr ⊚ f.arr, g.on.comp f.on⟩

@[simp] theorem arr_comp (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).arr = g.arr ⊚ f.arr := rfl

theorem comp_assoc (h : Y.Hom Z) (g : X.Hom Y) (f : W.Hom X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (X.Hom Y) := ⟨⟨X.zero Y, ⟨rfl, rfl⟩⟩⟩
instance : Add (X.Hom Y) := ⟨fun f g => ⟨f.arr + g.arr, ⟨f.on.src, f.on.tgt⟩⟩⟩
instance : Neg (X.Hom Y) := ⟨fun f => ⟨-f.arr, f.on.neg⟩⟩
instance : One (X.Hom X) := ⟨⟨X.id, ⟨rfl, rfl⟩⟩⟩
instance : Mul (X.Hom X) := ⟨comp⟩

@[simp] theorem arr_zero : (0 : X.Hom Y).arr = X.zero Y := rfl
@[simp] theorem arr_add (f g : X.Hom Y) : (f + g).arr = f.arr + g.arr := rfl
@[simp] theorem arr_neg (f : X.Hom Y) : (-f).arr = -f.arr := rfl

@[simp] theorem arr_one : (1 : X.Hom X).arr = X.id := rfl
@[simp] theorem arr_mul (f g : X.Hom X) : (f * g).arr = f.arr ⊚ g.arr := rfl

instance : AddCommGroup (X.Hom Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h))
  add_comm f g := ext (Arr.add_comm_of (f.par g))
  add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr]
    simp

@[simp] theorem arr_sub (f g : X.Hom Y) : (f - g).arr = f.arr - g.arr := rfl

@[simp] theorem one_comp (f : X.Hom Y) : (1 : Y.End).comp f = f :=
  ext (Arr.id_comp f.on.tgt)

@[simp] theorem comp_one (f : X.Hom Y) : f.comp 1 = f :=
  ext (Arr.comp_id f.on.src)

@[simp] theorem zero_comp (f : X.Hom Y) : (0 : Y.Hom Z).comp f = 0 := by
  apply ext
  simp

@[simp] theorem comp_zero (f : X.Hom Y) : f.comp (0 : Z.Hom X) = 0 := by
  apply ext
  simp

theorem add_comp (g g' : Y.Hom Z) (f : X.Hom Y) :
    (g + g').comp f = g.comp f + g'.comp f :=
  ext (Arr.add_comp (g.par g') _)

theorem comp_add (g : Y.Hom Z) (f f' : X.Hom Y) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext (Arr.comp_add _ (f.par f'))

instance : Ring (X.Hom X) where
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

end Hom

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
