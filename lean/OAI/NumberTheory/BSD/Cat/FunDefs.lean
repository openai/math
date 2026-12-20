module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Additive functors between concrete abelian categories

Core data. Length preservation *not* assumed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

namespace Obj.Hom
variable {C : Stage} {X Y Z : C.Obj}

def Exact (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) : Prop := f.range = g.ker
def LExact (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) : Prop := Function.Injective f ∧ f.Exact g
def RExact (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) : Prop := f.Exact g ∧ Function.Surjective g

/-- Short exact. -/
def Short (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) : Prop :=
  Function.Injective f ∧ f.Exact g ∧ Function.Surjective g

end Obj.Hom

structure AddFun (C D : Stage) where
  obj : C.Obj → D.Obj
  map {X Y : C.Obj} : (X ⟶ₒ Y) → (obj X ⟶ₒ obj Y)
  map_id (X) : map X.id = (obj X).id
  map_comp {X Y Z} (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : map (g.comp f) = (map g).comp (map f)
  map_add {X Y} (f g : X ⟶ₒ Y) : map (f + g) = map f + map g

namespace AddFun
open Obj
variable {C D E : Stage}

attribute [simp] map_id map_add map_comp

@[implicit_reducible] def id (C : Stage) : AddFun C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

@[implicit_reducible] def comp (G : AddFun D E) (F : AddFun C D) : AddFun C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id _ := by rw [F.map_id, G.map_id]
  map_comp _ _ := by rw [F.map_comp, G.map_comp]
  map_add _ _ := by rw [F.map_add, G.map_add]

variable (F : AddFun C D)

def cut {X} (U : X.Cut) : (F.obj X).Cut := (F.map U.incl).range

class LExact : Prop where
  map_lexact {X Y Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} : f.LExact g → (F.map f).LExact (F.map g)
class RExact : Prop where
  map_rexact {X Y Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} : f.RExact g → (F.map f).RExact (F.map g)
class Exact : Prop extends LExact F, RExact F
attribute [instance low] Exact.toLExact Exact.toRExact

class Faithful : Prop where
  injective_map {X Y} : Function.Injective (F.map (X := X) (Y := Y))

class Full : Prop where
  surjective_map {X Y} : Function.Surjective (F.map (X := X) (Y := Y))

class EssSurj : Prop where
  essSurj (x : D.Obj) : ∃ X, Nonempty (F.obj X ≅ₒ x)

export LExact (map_lexact)
export RExact (map_rexact)
export Faithful (injective_map)
export Full (surjective_map)
export EssSurj (essSurj)

@[ext] structure NatTrans (G : AddFun C D) where
  app (X) : F.obj X ⟶ₒ G.obj X
  naturality {X Y} (f : X ⟶ₒ Y) :
    (app Y).comp (F.map f) = (G.map f).comp (app X)

@[ext] structure NatIso (G : AddFun C D) where
  app (X) : F.obj X ≅ₒ G.obj X
  naturality {X Y} (f : X ⟶ₒ Y) :
    (app Y).hom.comp (F.map f) = (G.map f).comp (app X).hom

/-- Choice of image. -/
@[ext] structure Link (X : C.Obj) (x : D.Obj) where
  iso : F.obj X ≅ₒ x

def root (X) : F.Link X (F.obj X) := ⟨.refl _⟩

namespace Link

variable {F} {X Y : C.Obj} {x y : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y)

def map (f : X ⟶ₒ Y) : x ⟶ₒ y :=
  m.iso.hom.comp ((F.map f).comp l.iso.symm.hom)

def cut (U : X.Cut) : x.Cut := l.iso.hom.map (F.cut U)

def relHom (f : X ⟶ₒ Y) (f' : x ⟶ₒ y) : Prop := l.map m f = f'
def relIso (e : X ≅ₒ Y) (e' : x ≅ₒ y) : Prop := l.relHom m e.hom e'.hom
def relCut (U : X.Cut) (u : x.Cut) : Prop := l.cut U = u

end Link
end AddFun
end OAI.NumberTheory.ShaFiniteness.Stage
