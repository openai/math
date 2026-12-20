module

public import OAI.NumberTheory.BSD.AG.VB.Basic
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD
open AG

/-- A geometry, with optional tags for formal copies of bundles. -/
structure LexChart where
  X : Space
  tag : Type
  vb : tag → VB X

namespace LexChart

/-- Either a bundle or a tag. -/
inductive Obj (S : LexChart)
| ofVB (b : VB S.X)
| ofTag (t : S.tag)

/-- Underlying bundle. -/
abbrev Obj.vb {S : LexChart} : S.Obj → VB S.X
  | .ofVB b => b
  | .ofTag t => S.vb t

/-- Untagged chart. -/
@[instance_reducible] def empty (X : Space) : LexChart := ⟨X, Empty, Empty.elim⟩

end LexChart

/-- A left exact section functor to a concrete abelian category. -/
structure LexMod (S : LexChart) (C : Stage) where
  obj : S.Obj → C.Obj
  map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) : obj U ⟶ₒ obj V
  map_id (U : S.Obj) : map U U U.vb.id = (obj U).id
  map_comp (U V W : S.Obj) (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) :
    map U W (g.comp f) = (map V W g).comp (map U V f)
  map_add (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    map U V (f + g) = map U V f + map U V g
  map_ses (U V W : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} :
    VB.SES f g → (map U V f).LExact (map V W g)

namespace LexMod

variable {S : LexChart} {C D : Stage}
variable (F : LexMod S C)
variable {A A' B : VB S.X}

attribute [simp] map_id map_add

/-- On a VB. -/
abbrev «on» (A : VB S.X) : C.Obj := F.obj (.ofVB A)

/-- On a morphism of VBs. -/
def hom (f : A ⟶ᵥ B) : F.on A ⟶ₒ F.on B := F.map _ _ f

/-- On a line. -/
abbrev sec (L : Line S.X) := F.on L.vb

/-- On the trivial line. -/
abbrev base := F.sec 0

@[simp] theorem hom_id (A : VB S.X) : F.hom A.id = (F.on A).id :=
  F.map_id _

@[simp] theorem hom_comp (g : A' ⟶ᵥ B) (f : A ⟶ᵥ A') :
    F.hom (g.comp f) = (F.hom g).comp (F.hom f) :=
  F.map_comp (.ofVB A) (.ofVB A') (.ofVB B) g f

@[simp] theorem hom_add (f g : A ⟶ᵥ B) : F.hom (f + g) = F.hom f + F.hom g :=
  F.map_add _ _ _ _

theorem hom_ses {f : A ⟶ᵥ A'} {g : A' ⟶ᵥ B} (h : VB.SES f g) :
    (F.hom f).LExact (F.hom g) :=
  F.map_ses _ _ _ h

/-- Vanishing of the first cohomology, operationally. -/
structure Acyclic (A : VB S.X) : Prop where
  short {B D : VB S.X} {f : A ⟶ᵥ B} {g : B ⟶ᵥ D} :
    VB.SES f g → (F.hom f).Short (F.hom g)

/-- Exact functor. -/
def Exact := ∀ A, F.Acyclic A

/-- Linearity over chosen scalars. -/
structure IsLinear {K : Type} [CommRing K] [Over K S.X] (s : C.Scalars K) : Prop where
  map_smul (U V : S.Obj) (a : K) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (a • f) = s.act a (F.map U V f)

/-- Morphism of section functors. -/
structure Hom (G : LexMod S C) where
  app (U : S.Obj) : F.obj U ⟶ₒ G.obj U
  naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (app V).comp (F.map U V f) = (G.map U V f).comp (app U)

/-- Isomorphism of section functors. -/
structure Iso (G : LexMod S C) where
  app (U : S.Obj) : F.obj U ≅ₒ G.obj U
  naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (app V).hom.comp (F.map U V f) = (G.map U V f).comp (app U).hom

/-- Identity. -/
protected def id : F.Hom F where
  app U := (F.obj U).id
  naturality _ _ _ := rfl

@[simp] theorem id_app (U : S.Obj) : F.id.app U = (F.obj U).id := rfl

variable {F} {G H : LexMod S C}

namespace Hom

@[ext] theorem ext {e e' : F.Hom G} (h : ∀ U, e.app U = e'.app U) : e = e' := by
  cases e; cases e'; cases funext h; rfl

abbrev «on» (e : F.Hom G) (A : VB S.X) : F.on A ⟶ₒ G.on A :=
  e.app _

abbrev base (e : F.Hom G) : F.base ⟶ₒ G.base := e.on _

theorem naturality_apply (e : F.Hom G) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x : F.obj U) :
    e.app V (F.map U V f x) = G.map U V f (e.app U x) :=
  DFunLike.congr_fun (e.naturality U V f) x

def comp (e' : G.Hom H) (e : F.Hom G) : F.Hom H where
  app U := (e'.app U).comp (e.app U)
  naturality U V f := by ext; simp only [Obj.Hom.comp_apply, naturality_apply]

@[simp] theorem comp_app (e' : G.Hom H) (e : F.Hom G) (U : S.Obj) :
    (e'.comp e).app U = (e'.app U).comp (e.app U) := rfl

instance : Zero (F.Hom G) :=
  ⟨⟨fun _ => 0, by intros; simp⟩⟩

@[simp] theorem zero_app (U : S.Obj) : (0 : F.Hom G).app U = 0 := rfl

end Hom

namespace Iso

@[ext] theorem ext {e e' : F.Iso G} (h : ∀ U, e.app U = e'.app U) : e = e' := by
  cases e; cases e'; cases funext h; rfl

abbrev «on» (e : F.Iso G) (A : VB S.X) : F.on A ≅ₒ G.on A :=
  e.app _

abbrev base (e : F.Iso G) : F.base ≅ₒ G.base := e.on _

def hom (e : F.Iso G) : F.Hom G := ⟨fun U => (e.app U).hom, e.naturality⟩

@[simp] theorem hom_app (e : F.Iso G) (U : S.Obj) :
    e.hom.app U = (e.app U).hom := rfl

theorem naturality_apply (e : F.Iso G) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x : F.obj U) :
    e.app V (F.map U V f x) = G.map U V f (e.app U x) :=
  e.hom.naturality_apply U V f x

def refl (F : LexMod S C) : F.Iso F where
  app _ := .refl _
  naturality _ _ _ := rfl

@[simp] theorem refl_app (F : LexMod S C) (U : S.Obj) :
    (refl F).app U = .refl _ := rfl

def trans (e : F.Iso G) (e' : G.Iso H) : F.Iso H where
  app U := (e.app U).trans (e'.app U)
  naturality U V f := (e'.hom.comp e.hom).naturality U V f

@[simp] theorem trans_app (e : F.Iso G) (e' : G.Iso H) (U : S.Obj) :
    (e.trans e').app U = (e.app U).trans (e'.app U) := rfl

def symm (e : F.Iso G) : G.Iso F where
  app U := (e.app U).symm
  naturality U V f := by
    ext x
    apply (e.app V).injective
    simp only [Obj.Hom.comp_apply, Obj.Iso.hom_apply, Obj.Iso.apply_symm_apply, naturality_apply]

@[simp] theorem symm_app (e : F.Iso G) (U : S.Obj) :
    e.symm.app U = (e.app U).symm := rfl

end Iso

def Hom.iso (e : F.Hom G) (h : ∀ U, Function.Bijective (e.app U)) : F.Iso G where
  app U := ⟨_, h U⟩
  naturality := e.naturality

@[simp] theorem Hom.iso_hom (e : F.Hom G) (h) : (e.iso h).hom = e := rfl

section push

variable (F)

/-- Postcomposition by a left exact functor. -/
@[implicit_reducible] def push (P : AddFun C D) [P.LExact] : LexMod S D where
  obj U := P.obj (F.obj U)
  map U V f := P.map (F.map U V f)
  map_id _ := by rw [map_id, P.map_id]
  map_comp U V W g f := by rw [map_comp F U V W, P.map_comp]
  map_add _ _ _ _ := by rw [map_add, P.map_add]
  map_ses U V W _ _ h := P.map_lexact (F.map_ses U V W h)

theorem push_obj (P : AddFun C D) [P.LExact] (U : S.Obj) :
    (F.push P).obj U = P.obj (F.obj U) := rfl

theorem push_map (P : AddFun C D) [P.LExact] (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.push P).map U V f = P.map (F.map U V f) := rfl

end push

/-- Comparison with postcomposition. -/
abbrev Link (P : AddFun C D) [P.LExact] (F : LexMod S C) (G : LexMod S D) :=
  (F.push P).Iso G

/-- Objectwise link. -/
def Link.link {P : AddFun C D} [P.LExact] {G : LexMod S D}
    (l : Link P F G) (U : S.Obj) : P.Link (F.obj U) (G.obj U) :=
  ⟨l.app U⟩

@[simp] theorem Link.link_iso {P : AddFun C D} [P.LExact] {G : LexMod S D}
    (l : Link P F G) (U : S.Obj) : (l.link U).iso = l.app U := rfl

section zero

/-- Functor valued at a fixed zero object. -/
@[implicit_reducible] def trivialAt (S : LexChart) (X : C.Obj) [Subsingleton X] : LexMod S C where
  obj _ := X
  map _ _ _ := 0
  map_id _ := Obj.Hom.ext fun _ => Subsingleton.elim ..
  map_comp _ _ _ _ _ := rfl
  map_add _ _ _ _ := (zero_add _).symm
  map_ses _ _ _ _ _ _ := ⟨fun _ _ _ => Subsingleton.elim .., by
    ext x
    rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
    exact ⟨fun _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩⟩

instance : Zero (LexMod S C) where
  zero :=
    letI : Subsingleton (C.pi Empty.elim) := ⟨fun _ _ => funext fun i => i.elim⟩
    trivialAt S (C.pi Empty.elim)

instance : Inhabited (LexMod S C) := ⟨0⟩

instance (U : S.Obj) : Subsingleton ((0 : LexMod S C).obj U) :=
  ⟨fun _ _ => funext fun i => i.elim⟩

theorem zero_obj (U : S.Obj) :
    (0 : LexMod S C).obj U = C.pi Empty.elim := rfl

@[simp] theorem zero_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (0 : LexMod S C).map U V f = 0 := rfl

end zero

end LexMod
end OAI.NumberTheory.BSD
