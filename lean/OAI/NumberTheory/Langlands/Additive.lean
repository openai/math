module

public import OAI.NumberTheory.Langlands.EntropyLabels
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.PUnit

/-!
# Additive labels

Whenever we discuss predicates and the emission order, we use labels
equipped with abelian group laws. This choice can vary without changing
the label and its space of states.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A label equipped with an abelian group structure with allowed operations. -/
structure ALab (K : LabelKit) where
  carrier : Type
  str : K.Str carrier
  [addCommGroup : AddCommGroup carrier]
  plus : K.test (K.rawProd str str) str (fun x => x.1 + x.2)
  minus : K.test str str (fun x => -x)

attribute [instance] ALab.addCommGroup

variable {K : LabelKit}

instance : CoeSort (ALab K) Type := ⟨ALab.carrier⟩
attribute [coe] ALab.carrier

/-- Forget addition on a label. -/
abbrev ALab.lab (A : ALab K) : Lab K := ⟨A, A.str⟩

namespace Lab.IsMap

variable {X : Lab K}

theorem add (A : ALab K) {f g : X → A} (hf : IsMap X A.lab f) (hg : IsMap X A.lab g) :
    IsMap X A.lab (fun x => f x + g x) :=
  have h : IsMap (A.lab.prod A.lab) A.lab (fun x => x.1 + x.2) := A.plus
  h.comp (hf.pair hg)

theorem neg (A : ALab K) {f : X → A} (hf : IsMap X A.lab f) :
    IsMap X A.lab (fun x => -f x) :=
  have h : IsMap A.lab A.lab (fun x => -x) := A.minus
  h.comp hf

theorem sub (A : ALab K) {f g : X → A} (hf : IsMap X A.lab f) (hg : IsMap X A.lab g) :
    IsMap X A.lab (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add A (hg.neg A)

end Lab.IsMap

/-- Product with componentwise addition. -/
@[instance_reducible] def ALab.prod (A B : ALab K) : ALab K where
  carrier := A × B
  str := K.rawProd A.str B.str
  plus := by
    let X := A.lab.prod B.lab
    exact (((Lab.IsMap.fst X X).fst_comp).add A (Lab.IsMap.snd X X).fst_comp).pair
      ((Lab.IsMap.fst X X).snd_comp.add B (Lab.IsMap.snd X X).snd_comp)
  minus := ((Lab.IsMap.fst A.lab B.lab).neg A).pair ((Lab.IsMap.snd A.lab B.lab).neg B)

/-- Unit additive label. -/
abbrev LabelKit.aunit (K : LabelKit) : ALab K where
  carrier := Unit
  str := K.rawUnit
  plus := K.test_const _ _ ()
  minus := K.test_const _ _ ()

namespace ALab

open Lab

/-- Allowed additive map. -/
structure Hom (A B : ALab K) where
  addHom : A →+ B
  isMap' : IsMap A.lab B.lab addHom

variable {A B C D : ALab K}

namespace Hom

instance : FunLike (Hom A B) A B where
  coe f := f.addHom
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ he
    cases DFunLike.coe_injective (show ⇑f = ⇑g from he)
    rfl

instance : AddMonoidHomClass (Hom A B) A B where
  map_zero f := f.addHom.map_zero
  map_add f := f.addHom.map_add

lemma isMap (f : Hom A B) : IsMap A.lab B.lab f := f.isMap'

@[ext]
lemma ext {f g : Hom A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Forget additivity. -/
def toMap (f : Hom A B) : Map A.lab B.lab := ⟨f, f.isMap⟩

/-- Identity. -/
def id (A : ALab K) : Hom A A :=
  ⟨AddMonoidHom.id A, .id A.lab⟩

/-- Composition. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.addHom.comp f.addHom, g.isMap.comp f.isMap⟩

instance : Zero (Hom A B) where
  zero := ⟨0, .const A.lab B.lab 0⟩

/-- First projection. -/
def fst (A B : ALab K) : Hom (A.prod B) A :=
  ⟨AddMonoidHom.fst A B, .fst A.lab B.lab⟩

/-- Second projection. -/
def snd (A B : ALab K) : Hom (A.prod B) B :=
  ⟨AddMonoidHom.snd A B, .snd A.lab B.lab⟩

/-- Pairing. -/
def pair (f : Hom A B) (g : Hom A C) : Hom A (B.prod C) :=
  ⟨f.addHom.prod g.addHom, f.isMap.pair g.isMap⟩

/-- Product. -/
def prod (f : Hom A C) (g : Hom B D) : Hom (A.prod B) (C.prod D) :=
  pair (f.comp (fst _ _)) (g.comp (snd _ _))

@[simp] lemma mk_apply (f : A →+ B) (h : IsMap A.lab B.lab f) (x : A) :
    mk f h x = f x := rfl

@[simp] lemma addHom_apply (f : Hom A B) (x : A) : f.addHom x = f x := rfl

@[simp] lemma toMap_apply (f : Hom A B) (x : A) : f.toMap x = f x := rfl

@[simp] lemma id_apply (A : ALab K) (x : A) : id A x = x := rfl

@[simp] lemma comp_apply (g : Hom B C) (f : Hom A B) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp] lemma zero_apply (x : A) : (0 : Hom A B) x = 0 := rfl

@[simp] lemma fst_apply (A B : ALab K) (x : A.prod B) : fst A B x = x.1 := rfl

@[simp] lemma snd_apply (A B : ALab K) (x : A.prod B) : snd A B x = x.2 := rfl

@[simp] lemma pair_apply (f : Hom A B) (g : Hom A C) (x : A) :
    f.pair g x = (f x, g x) := rfl

@[simp] lemma prod_apply (f : Hom A C) (g : Hom B D) (x : A.prod B) :
    f.prod g x = (f x.1, g x.2) := rfl

end Hom

end ALab

unif_hint {K : LabelKit} (a b : ALab K) (x y : Lab K) where
  a.lab ≟ x
  b.lab ≟ y
  ⊢ (a.prod b).lab ≟ x.prod y

end OAI.NumberTheory.Langlands
