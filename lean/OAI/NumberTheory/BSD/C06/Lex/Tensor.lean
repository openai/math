module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Tensoring section functors with objects

`F.tensLeft X`, `F.tensRight X`, both using `[X.tensLeft.Exact]`.
If `hX : X.Flat`, can supply by `haveI := hX.leftExact`.

`t.tensLeft f` etc for morphisms (variable on both sides).

This is pointwise tensoring with a constant object, not
external product.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]

instance (priority := low) : C.unit.tensLeft.Exact := flat_unit C

instance (priority := low) (X Y : C.Obj) [hx : X.tensLeft.Exact] [hy : Y.tensLeft.Exact] :
    (X ⊗ₒ Y).tensLeft.Exact := Flat.tens hx hy

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S : LexChart} {C : Stage} [C.Tensor]
variable {F G H : LexMod S C}

section tensLeft

variable (X : C.Obj) {Y Z : C.Obj}
variable [hx : X.tensLeft.Exact] [Y.tensLeft.Exact] [Z.tensLeft.Exact]

variable (F) in
@[implicit_reducible] def tensLeft : LexMod S C :=
  F.push X.tensLeft

variable (F) in
theorem tensLeft_obj (U : S.Obj) :
    (F.tensLeft X).obj U = X ⊗ₒ F.obj U := rfl

variable (F) in
theorem tensLeft_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.tensLeft X).map U V f = X.id ⊗ₕ F.map U V f := rfl

variable (F) in
theorem tensLeft_hom {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.tensLeft X).hom f = X.id ⊗ₕ F.hom f := rfl

theorem Acyclic.tensLeft {V : VB S.X} (h : F.Acyclic V) :
    (F.tensLeft X).Acyclic V :=
  ⟨fun hs => (h.short hs).id_tens hx⟩

theorem Exact.tensLeft (h : F.Exact) : (F.tensLeft X).Exact :=
  fun _ => (h _).tensLeft X

theorem IsLinear.tensLeft {K : Type} [CommRing K] [Over K S.X]
    {k : C.KLin K} (h : F.IsLinear k.toScalars) :
    (F.tensLeft X).IsLinear k.toScalars := by
  refine ⟨fun U V r f => ?_⟩
  rw [tensLeft_map, tensLeft_map, h.map_smul]
  exact (k.act_tens' ..).symm

variable {X}

def Hom.tensLeft (t : F.Hom G) (g : X ⟶ₒ Y) : (F.tensLeft X).Hom (G.tensLeft Y) where
  app U := g ⊗ₕ t.app U
  naturality U V f := by
    rw [tensLeft_map, tensLeft_map, ← Obj.Hom.tens_comp, ← Obj.Hom.tens_comp,
      t.naturality]
    rfl

@[simp] theorem Hom.tensLeft_app (t : F.Hom G) (g : X ⟶ₒ Y) (U : S.Obj) :
    (t.tensLeft g).app U = g ⊗ₕ t.app U := rfl

@[simp] theorem id_tensLeft_id :
    F.id.tensLeft X.id = (F.tensLeft X).id :=
  Hom.ext fun _ => Obj.id_tens_id _ _

theorem Hom.tensLeft_comp (s : G.Hom H) (t : F.Hom G) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (s.comp t).tensLeft (g ∘ₒ f) = (s.tensLeft g).comp (t.tensLeft f) :=
  Hom.ext fun _ => Obj.Hom.tens_comp ..

variable (F) in
def mapTensLeft (g : X ⟶ₒ Y) : (F.tensLeft X).Hom (F.tensLeft Y) :=
  F.id.tensLeft g

variable (F) in
@[simp] theorem mapTensLeft_app (g : X ⟶ₒ Y) (U : S.Obj) :
    (F.mapTensLeft g).app U = g ⊗ₕ (F.obj U).id := rfl

@[simp] theorem mapTensLeft_id :
    F.mapTensLeft X.id = (F.tensLeft X).id := id_tensLeft_id

variable (F) in
theorem mapTensLeft_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    F.mapTensLeft (g ∘ₒ f) = (F.mapTensLeft g).comp (F.mapTensLeft f) :=
  Hom.tensLeft_comp F.id F.id g f

def Iso.tensLeft (e : F.Iso G) (g : X ≅ₒ Y) : (F.tensLeft X).Iso (G.tensLeft Y) where
  app U := g.tens (e.app U)
  naturality := (e.hom.tensLeft g.hom).naturality

@[simp] theorem Iso.tensLeft_app (e : F.Iso G) (g : X ≅ₒ Y) (U : S.Obj) :
    (e.tensLeft g).app U = g.tens (e.app U) := rfl

theorem Iso.tensLeft_hom (e : F.Iso G) (g : X ≅ₒ Y) :
    (e.tensLeft g).hom = e.hom.tensLeft g.hom := rfl

variable (F)

def unitLeft : (F.tensLeft C.unit).Iso F where
  app U := (F.obj U).unitLeft
  naturality _ _ _ := Obj.unitLeft_nat _

@[simp] theorem unitLeft_app (U : S.Obj) :
    (F.unitLeft.app U) = (F.obj U).unitLeft := rfl

end tensLeft

section tensRight

variable (X : C.Obj) {Y Z : C.Obj}
variable [hx : X.tensLeft.Exact] [Y.tensLeft.Exact] [Z.tensLeft.Exact]

variable (F) in
@[implicit_reducible] def tensRight : LexMod S C :=
  haveI := Obj.Flat.rightExact hx
  F.push X.tensRight

variable (F) in
theorem tensRight_obj (U : S.Obj) :
    (F.tensRight X).obj U = F.obj U ⊗ₒ X := rfl

variable (F) in
theorem tensRight_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.tensRight X).map U V f = F.map U V f ⊗ₕ X.id := rfl

variable (F) in
theorem tensRight_hom {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.tensRight X).hom f = F.hom f ⊗ₕ X.id := rfl

theorem Acyclic.tensRight {V : VB S.X} (h : F.Acyclic V) :
    (F.tensRight X).Acyclic V :=
  ⟨fun hs => (h.short hs).tens_id hx⟩

theorem Exact.tensRight (h : F.Exact) : (F.tensRight X).Exact :=
  fun _ => (h _).tensRight X

theorem IsLinear.tensRight {K : Type} [CommRing K] [Over K S.X]
    {k : C.KLin K} (h : F.IsLinear k.toScalars) :
    (F.tensRight X).IsLinear k.toScalars := by
  refine ⟨fun U V r f => ?_⟩
  rw [tensRight_map, tensRight_map, h.map_smul]
  exact (k.act_tens ..).symm

variable {X}

def Hom.tensRight (t : F.Hom G) (g : X ⟶ₒ Y) : (F.tensRight X).Hom (G.tensRight Y) where
  app U := t.app U ⊗ₕ g
  naturality U V f := by
    rw [tensRight_map, tensRight_map, ← Obj.Hom.tens_comp, ← Obj.Hom.tens_comp,
      t.naturality]
    rfl

@[simp] theorem Hom.tensRight_app (t : F.Hom G) (g : X ⟶ₒ Y) (U : S.Obj) :
    (t.tensRight g).app U = t.app U ⊗ₕ g := rfl

@[simp] theorem id_tensRight_id :
    F.id.tensRight X.id = (F.tensRight X).id :=
  Hom.ext fun _ => Obj.id_tens_id _ _

theorem Hom.tensRight_comp (s : G.Hom H) (t : F.Hom G) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (s.comp t).tensRight (g ∘ₒ f) = (s.tensRight g).comp (t.tensRight f) :=
  Hom.ext fun _ => Obj.Hom.tens_comp ..

variable (F) in
def mapTensRight (g : X ⟶ₒ Y) : (F.tensRight X).Hom (F.tensRight Y) :=
  F.id.tensRight g

variable (F) in
@[simp] theorem mapTensRight_app (g : X ⟶ₒ Y) (U : S.Obj) :
    (F.mapTensRight g).app U = (F.obj U).id ⊗ₕ g := rfl

@[simp] theorem mapTensRight_id :
    F.mapTensRight X.id = (F.tensRight X).id := id_tensRight_id

variable (F) in
theorem mapTensRight_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    F.mapTensRight (g ∘ₒ f) = (F.mapTensRight g).comp (F.mapTensRight f) :=
  Hom.tensRight_comp F.id F.id g f

def Iso.tensRight (e : F.Iso G) (g : X ≅ₒ Y) : (F.tensRight X).Iso (G.tensRight Y) where
  app U := (e.app U).tens g
  naturality := (e.hom.tensRight g.hom).naturality

@[simp] theorem Iso.tensRight_app (e : F.Iso G) (g : X ≅ₒ Y) (U : S.Obj) :
    (e.tensRight g).app U = (e.app U).tens g := rfl

theorem Iso.tensRight_hom (e : F.Iso G) (g : X ≅ₒ Y) :
    (e.tensRight g).hom = e.hom.tensRight g.hom := rfl

variable (F)

def unitRight : (F.tensRight C.unit).Iso F where
  app U := (F.obj U).unitRight
  naturality _ _ _ := Obj.unitRight_nat _

@[simp] theorem unitRight_app (U : S.Obj) :
    (F.unitRight.app U) = (F.obj U).unitRight := rfl

end tensRight

section structureIso

variable (F)
variable (X Y : C.Obj) [X.tensLeft.Exact] [Y.tensLeft.Exact]

def tensBraid : (F.tensLeft X).Iso (F.tensRight X) where
  app U := X.braid (F.obj U)
  naturality _ _ _ := Obj.braid_nat _ _

@[simp] theorem tensBraid_app (U : S.Obj) :
    (F.tensBraid X).app U = X.braid (F.obj U) := rfl

def assocLeft : (F.tensLeft (X ⊗ₒ Y)).Iso ((F.tensLeft Y).tensLeft X) where
  app U := X.assoc Y (F.obj U)
  naturality U V f := by
    have h := Obj.assoc_nat X.id Y.id (F.map U V f)
    rw [Obj.id_tens_id] at h
    exact h

def assocRight : ((F.tensRight X).tensRight Y).Iso (F.tensRight (X ⊗ₒ Y)) where
  app U := (F.obj U).assoc X Y
  naturality U V f := by
    have h := Obj.assoc_nat (F.map U V f) X.id Y.id
    rw [Obj.id_tens_id] at h
    exact h

def assocMid : ((F.tensLeft X).tensRight Y).Iso ((F.tensRight Y).tensLeft X) where
  app U := X.assoc (F.obj U) Y
  naturality _ _ _ := Obj.assoc_nat _ _ _

@[simp] theorem assocLeft_app (U : S.Obj) :
    (F.assocLeft X Y).app U = X.assoc Y (F.obj U) := rfl

@[simp] theorem assocRight_app (U : S.Obj) :
    (F.assocRight X Y).app U = (F.obj U).assoc X Y := rfl

@[simp] theorem assocMid_app (U : S.Obj) :
    (F.assocMid X Y).app U = X.assoc (F.obj U) Y := rfl

end structureIso

section link

variable {D : Stage} [D.Tensor] {P : AddFun C D} [P.LExact] [P.Monoidal]
  {F' : LexMod S D} {X : C.Obj} {X' : D.Obj}
  [X.tensLeft.Exact] [X'.tensLeft.Exact]
  (l : Link P F F') (m : P.Link X X')

def Link.tensLeft : Link P (F.tensLeft X) (F'.tensLeft X') where
  app U := (m.tens (l.link U)).iso
  naturality U V f := ((m.tens (l.link U)).relHom_iff _).mp <|
    m.rel_id.tens (((l.link U).relHom_iff (l.link V)).mpr (l.naturality U V f))

def Link.tensRight : Link P (F.tensRight X) (F'.tensRight X') where
  app U := ((l.link U).tens m).iso
  naturality U V f := (((l.link U).tens m).relHom_iff _).mp <|
    (((l.link U).relHom_iff (l.link V)).mpr (l.naturality U V f)).tens m.rel_id

theorem Link.tensLeft_link (U : S.Obj) :
    (l.tensLeft m).link U = m.tens (l.link U) := rfl

theorem Link.tensRight_link (U : S.Obj) :
    (l.tensRight m).link U = (l.link U).tens m := rfl

end link

end OAI.NumberTheory.BSD.LexMod
