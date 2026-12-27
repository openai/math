module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Affine twist reindexing
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SharedCat

structure TMap (T U : Type*) [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U] where
  toFun : T → U
  lin : T →+o U
  add (x y : T) : toFun (x+y) = toFun x + lin y

variable {T U V : Type*}
variable [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U]
variable [AddCommGroup V] [Preorder V]

namespace TMap

instance : CoeFun (TMap T U) (fun _ => T → U) := ⟨toFun⟩

variable (f : TMap T U) (g : TMap U V)

theorem sub (x y : T) : f (x-y) = f x - f.lin y := by
  rw [sub_eq_add_neg, f.add, map_neg, sub_eq_add_neg]

theorem sub_apply (x y : T) : f x - f y = f.lin (x-y) :=
  (sub_eq_iff_eq_add'.mpr (by rw [← f.add, add_sub_cancel]))

theorem zero_add_lin (x : T) : f 0 + f.lin x = f x := by rw [← f.add, zero_add]

@[ext]
theorem ext {f f' : TMap T U} (h : ∀ x, f x = f' x) : f = f' := by
  have : f.lin = f'.lin := by
    ext x
    rw [← add_right_inj (a := f 0), f.zero_add_lin, h, h, f'.zero_add_lin]
  have h' : f.toFun = f'.toFun := funext h
  cases f; cases f'
  congr


def ofHom (l : T →+o U) : TMap T U :=
  ⟨l, l, map_add _⟩

def shift (u : U) : TMap T U :=
  ⟨fun x => f x + u, f.lin, fun x y => by rw [f.add, add_right_comm]⟩

def withOffset (u : U) (l : T →+o U) : TMap T U :=
  ⟨fun x => u + l x, l, fun x y => by rw [map_add, add_assoc]⟩

def trans : TMap T V :=
  ⟨fun x => g (f x), g.lin.comp f.lin, fun x y => by rw [f.add, g.add]; rfl⟩

def id (T : Type*) [AddCommGroup T] [Preorder T] : TMap T T :=
  ofHom (OrderAddMonoidHom.id T)

def translate (u : T) : TMap T T := (id T).shift u

@[simp] theorem ofHom_apply (l : T →+o U) (x) : ofHom l x = l x := rfl
@[simp] theorem ofHom_lin (l : T →+o U) : (ofHom l).lin = l := rfl
@[simp] theorem shift_apply (u : U) (x) : f.shift u x = f x + u := rfl
@[simp] theorem shift_lin (u : U) : (f.shift u).lin = f.lin := rfl
@[simp] theorem withOffset_apply (u : U) (l : T →+o U) (x) : withOffset u l x = u + l x := rfl
@[simp] theorem withOffset_lin (u : U) (l : T →+o U) : (withOffset u l).lin = l := rfl
@[simp] theorem trans_apply (x) : f.trans g x = g (f x) := rfl
@[simp] theorem trans_lin (x) : (f.trans g).lin x = g.lin (f.lin x) := rfl
@[simp] theorem id_apply (x) : id T x = x := rfl
@[simp] theorem id_lin (x) : (id T).lin x = x := rfl
@[simp] theorem translate_apply (u : T) (x) : translate u x = x + u := rfl
@[simp] theorem translate_lin (u : T) (x) : (translate u).lin x = x := rfl

variable [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]

def cut : Cut T →+o Cut U where
  toFun p := ⟨f.lin p, map_nonneg _ p.2⟩
  monotone' := fun _ _ h => f.lin.monotone' h
  map_zero' := Subtype.ext (map_zero f.lin)
  map_add' _ _ := Subtype.ext (map_add f.lin _ _)

@[simp] theorem coe_cut (p : Cut T) : (f.cut p : U) = f.lin p := rfl
@[simp] theorem id_cut (p : Cut T) : (id T).cut p = p := rfl
@[simp] theorem shift_cut (u : U) : (f.shift u).cut = f.cut := rfl
@[simp] theorem translate_cut (u : T) (p) : (translate u).cut p = p := rfl
@[simp] theorem trans_cut (p) : (f.trans g).cut p = g.cut (f.cut p) := rfl

theorem monotone : Monotone f :=
  fun _ _ h => sub_nonneg.mp (by rw [f.sub_apply]; exact map_nonneg _ (sub_nonneg.mpr h))

@[simp] theorem cut_ofLE {x y : T} (h : x ≤ y) :
    f.cut (Cut.ofLE h) = Cut.ofLE (f.monotone h) :=
  Subtype.ext (f.sub_apply _ _).symm

def functor : T ⥤ U := f.monotone.functor

@[simp] theorem functor_obj (x : T) : f.functor.obj x = f x := rfl

end TMap
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
