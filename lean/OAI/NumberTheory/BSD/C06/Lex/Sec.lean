module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.AG.VB.More

/-!
# Section data on a family of bundles

* `SecData B C`: additive action on a family `B : I → VB X`, no exactness required.
* `VB.Cogen B`: cogeneration (strong sense with copies of one probe at a time).
* `F.data` for a `LexMod`; `F.restrict` to a family; `T.restrict` further.

For simplicity and to reduce elaboration overhead, we keep this structure separate
from `LexMod`, even at the cost of duplicating some definitions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD
open AG

variable {X : Space} {I : Type*}

/-- Additive section data on a family of bundles. -/
structure SecData (B : I → VB X) (C : Stage) where
  obj : I → C.Obj
  map (U V : I) (f : B U ⟶ᵥ B V) : obj U ⟶ₒ obj V
  map_id (U : I) : map U U (B U).id = (obj U).id
  map_comp (U V W : I) (g : B V ⟶ᵥ B W) (f : B U ⟶ᵥ B V) :
    map U W (g.comp f) = (map V W g).comp (map U V f)
  map_add (U V : I) (f g : B U ⟶ᵥ B V) :
    map U V (f + g) = map U V f + map U V g

namespace SecData

variable {B : I → VB X} {C D : Stage}
variable (F : SecData B C)

attribute [simp] map_id map_add

@[simp] theorem map_zero (U V : I) : F.map U V 0 = 0 := by
  simpa using F.map_add U V 0 0

/-- Mapping as an additive homomorphism. -/
def mapAddHom (U V : I) :
    (B U ⟶ᵥ B V) →+ (F.obj U ⟶ₒ F.obj V) where
  toFun := F.map U V
  map_zero' := F.map_zero U V
  map_add' := F.map_add U V

@[simp] theorem mapAddHom_apply (U V : I) (f : B U ⟶ᵥ B V) :
    F.mapAddHom U V f = F.map U V f := rfl

@[simp] theorem map_neg (U V : I) (f : B U ⟶ᵥ B V) :
    F.map U V (-f) = -(F.map U V f) :=
  (F.mapAddHom U V).map_neg _

@[simp] theorem map_sub (U V : I) (f g : B U ⟶ᵥ B V) :
    F.map U V (f - g) = F.map U V f - F.map U V g :=
  (F.mapAddHom U V).map_sub _ _

@[simp] theorem map_sum {ι : Type*} (U V : I) (s : Finset ι)
    (f : ι → (B U ⟶ᵥ B V)) :
    F.map U V (∑ i ∈ s, f i) = ∑ i ∈ s, F.map U V (f i) :=
  _root_.map_sum (F.mapAddHom U V) _ _

theorem map_comp_apply (U V W : I)
    (g : B V ⟶ᵥ B W) (f : B U ⟶ᵥ B V) (x : F.obj U) :
    F.map U W (g.comp f) x = F.map V W g (F.map U V f x) :=
  DFunLike.congr_fun (F.map_comp U V W g f) x

theorem map_congr (U V : I) {f g : B U ⟶ᵥ B V} (h : f = g) :
    F.map U V f = F.map U V g := congrArg _ h

/-- On an isomorphism. -/
def mapIso (U V : I) (e : B U ≃ᵥ B V) : F.obj U ≅ₒ F.obj V where
  hom := F.map _ _ e.hom
  bijective := by
    refine Function.bijective_iff_has_inverse.mpr ⟨F.map V U e.inv, ?_, ?_⟩
    · intro x
      rw [← map_comp_apply, e.inv_hom, map_id, Obj.id_apply]
    · intro x
      rw [← map_comp_apply, e.hom_inv, map_id, Obj.id_apply]

theorem mapIso_hom (U V : I) (e : B U ≃ᵥ B V) :
    (F.mapIso U V e).hom = F.map _ _ e.hom := rfl

theorem mapIso_apply (U V : I) (e : B U ≃ᵥ B V) (x : F.obj U) :
    F.mapIso U V e x = F.map _ _ e.hom x := rfl

theorem mapIso_symm_apply (U V : I) (e : B U ≃ᵥ B V) (x : F.obj V) :
    (F.mapIso U V e).symm x = F.map _ _ e.inv x := by
  apply (F.mapIso U V e).injective
  rw [Obj.Iso.apply_symm_apply, mapIso_apply, ← map_comp_apply, e.hom_inv,
    map_id, Obj.id_apply]

theorem mapIso_symm_hom (U V : I) (e : B U ≃ᵥ B V) :
    (F.mapIso U V e).symm.hom = F.map _ _ e.inv :=
  Obj.Hom.ext fun _ => F.mapIso_symm_apply ..

@[simp] theorem mapIso_refl (U : I) :
    F.mapIso U U (.refl _) = .refl _ :=
  Obj.Iso.ext fun x => DFunLike.congr_fun (F.map_id U) x

theorem mapIso_trans (U V W : I) (e : B U ≃ᵥ B V) (e' : B V ≃ᵥ B W) :
    F.mapIso U W (e.trans e') = (F.mapIso U V e).trans (F.mapIso V W e') :=
  Obj.Iso.ext fun x => F.map_comp_apply U V W _ _ x

@[simp] theorem mapIso_symm (U V : I) (e : B U ≃ᵥ B V) :
    F.mapIso V U e.symm = (F.mapIso U V e).symm :=
  Obj.Iso.ext fun x => (F.mapIso_symm_apply U V e x).symm

/-- Linearity over chosen scalars. -/
structure IsLinear {K : Type} [CommRing K] [Over K X] (s : C.Scalars K) : Prop where
  map_smul (U V : I) (a : K) (f : B U ⟶ᵥ B V) :
    F.map U V (a • f) = s.act a (F.map U V f)

/-- Morphism of section functors. -/
structure Hom (G : SecData B C) where
  app (U : I) : F.obj U ⟶ₒ G.obj U
  naturality (U V : I) (f : B U ⟶ᵥ B V) :
    (app V).comp (F.map U V f) = (G.map U V f).comp (app U)

/-- Isomorphism of section functors. -/
structure Iso (G : SecData B C) where
  app (U : I) : F.obj U ≅ₒ G.obj U
  naturality (U V : I) (f : B U ⟶ᵥ B V) :
    (app V).hom.comp (F.map U V f) = (G.map U V f).comp (app U).hom

/-- Identity. -/
protected def id : F.Hom F where
  app U := (F.obj U).id
  naturality _ _ _ := rfl

@[simp] theorem id_app (U : I) : F.id.app U = (F.obj U).id := rfl

variable {F} {G H : SecData B C}

namespace Hom

@[ext] theorem ext {e e' : F.Hom G} (h : ∀ U, e.app U = e'.app U) : e = e' := by
  cases e; cases e'; cases funext h; rfl

theorem naturality_apply (e : F.Hom G) (U V : I) (f : B U ⟶ᵥ B V) (x : F.obj U) :
    e.app V (F.map U V f x) = G.map U V f (e.app U x) :=
  DFunLike.congr_fun (e.naturality U V f) x

def comp (e' : G.Hom H) (e : F.Hom G) : F.Hom H where
  app U := (e'.app U).comp (e.app U)
  naturality U V f := by ext; simp only [Obj.Hom.comp_apply, naturality_apply]

@[simp] theorem comp_app (e' : G.Hom H) (e : F.Hom G) (U : I) :
    (e'.comp e).app U = (e'.app U).comp (e.app U) := rfl

instance : Zero (F.Hom G) :=
  ⟨⟨fun _ => 0, by intros; simp⟩⟩

@[simp] theorem zero_app (U : I) : (0 : F.Hom G).app U = 0 := rfl

end Hom

namespace Iso

@[ext] theorem ext {e e' : F.Iso G} (h : ∀ U, e.app U = e'.app U) : e = e' := by
  cases e; cases e'; cases funext h; rfl

def hom (e : F.Iso G) : F.Hom G := ⟨fun U => (e.app U).hom, e.naturality⟩

@[simp] theorem hom_app (e : F.Iso G) (U : I) :
    e.hom.app U = (e.app U).hom := rfl

theorem naturality_apply (e : F.Iso G) (U V : I) (f : B U ⟶ᵥ B V) (x : F.obj U) :
    e.app V (F.map U V f x) = G.map U V f (e.app U x) :=
  e.hom.naturality_apply U V f x

def refl (F : SecData B C) : F.Iso F where
  app _ := .refl _
  naturality _ _ _ := rfl

@[simp] theorem refl_app (F : SecData B C) (U : I) :
    (refl F).app U = .refl _ := rfl

def trans (e : F.Iso G) (e' : G.Iso H) : F.Iso H where
  app U := (e.app U).trans (e'.app U)
  naturality U V f := (e'.hom.comp e.hom).naturality U V f

@[simp] theorem trans_app (e : F.Iso G) (e' : G.Iso H) (U : I) :
    (e.trans e').app U = (e.app U).trans (e'.app U) := rfl

def symm (e : F.Iso G) : G.Iso F where
  app U := (e.app U).symm
  naturality U V f := by
    ext x
    apply (e.app V).injective
    simp only [Obj.Hom.comp_apply, Obj.Iso.hom_apply, Obj.Iso.apply_symm_apply, naturality_apply]

@[simp] theorem symm_app (e : F.Iso G) (U : I) :
    e.symm.app U = (e.app U).symm := rfl

end Iso

def Hom.iso (e : F.Hom G) (h : ∀ U, Function.Bijective (e.app U)) : F.Iso G where
  app U := ⟨_, h U⟩
  naturality := e.naturality

@[simp] theorem Hom.iso_hom (e : F.Hom G) (h) : (e.iso h).hom = e := rfl

section push

variable (F)

/-- Postcomposition by a target additive functor. -/
@[implicit_reducible] def push (P : AddFun C D) : SecData B D where
  obj U := P.obj (F.obj U)
  map U V f := P.map (F.map U V f)
  map_id _ := by rw [map_id, P.map_id]
  map_comp U V W g f := by rw [map_comp F U V W, P.map_comp]
  map_add _ _ _ _ := by rw [map_add, P.map_add]

theorem push_obj (P : AddFun C D) (U : I) :
    (F.push P).obj U = P.obj (F.obj U) := rfl

theorem push_map (P : AddFun C D) (U V : I) (f : B U ⟶ᵥ B V) :
    (F.push P).map U V f = P.map (F.map U V f) := rfl

end push

section restrict

variable {J : Type*}

/-- Restrict to a subfamily. -/
@[implicit_reducible] def restrict (F : SecData B C) (i : J → I) :
    SecData (fun j => B (i j)) C where
  obj j := F.obj (i j)
  map j k := F.map (i j) (i k)
  map_id j := F.map_id (i j)
  map_comp j k k' := F.map_comp (i j) (i k) (i k')
  map_add j k := F.map_add (i j) (i k)

theorem restrict_obj (F : SecData B C) (i : J → I) (j : J) :
    (F.restrict i).obj j = F.obj (i j) := rfl

theorem restrict_map (F : SecData B C) (i : J → I) (j k : J) (f : B (i j) ⟶ᵥ B (i k)) :
    (F.restrict i).map j k f = F.map (i j) (i k) f := rfl

def Hom.restrict (e : F.Hom G) (i : J → I) :
    (F.restrict i).Hom (G.restrict i) where
  app j := e.app (i j)
  naturality j k := e.naturality (i j) (i k)

def Iso.restrict (e : F.Iso G) (i : J → I) :
    (F.restrict i).Iso (G.restrict i) where
  app j := e.app (i j)
  naturality j k := e.naturality (i j) (i k)

theorem Hom.restrict_app (e : F.Hom G) (i : J → I) (j : J) :
    (e.restrict i).app j = e.app (i j) := rfl

theorem Iso.restrict_app (e : F.Iso G) (i : J → I) (j : J) :
    (e.restrict i).app j = e.app (i j) := rfl

end restrict

end SecData

namespace AG.VB

/-- Cogenerating family (in a strong form). -/
def Cogen (B : I → VB X) : Prop :=
  ∀ V : VB X, ∃ (i : I) (n : ℕ)
    (f : V ⟶ᵥ VB.pi (fun _ : Fin n => B i)), f.Inj

end AG.VB

namespace LexMod

variable {S : LexChart} {C : Stage} {F G : LexMod S C}

/-- Cogen for tagged probes. -/
abbrev Cogen (U : I → S.Obj) := VB.Cogen fun i => (U i).vb

/-- Forget left exactness. -/
@[implicit_reducible] def data (F : LexMod S C) :
    SecData (fun V : S.Obj => V.vb) C where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  map_add := F.map_add

theorem data_obj (F : LexMod S C) (V : S.Obj) : F.data.obj V = F.obj V := rfl

theorem data_map (F : LexMod S C) (V W : S.Obj) (f : V.vb ⟶ᵥ W.vb) :
    F.data.map V W f = F.map V W f := rfl

/-- Restrict to the probes `U`. -/
@[implicit_reducible] def restrict (F : LexMod S C) (U : I → S.Obj) :
    SecData (fun i => (U i).vb) C :=
  F.data.restrict U

theorem restrict_obj (F : LexMod S C) (U : I → S.Obj) (i : I) :
    (F.restrict U).obj i = F.obj (U i) := rfl

theorem restrict_map (F : LexMod S C) (U : I → S.Obj)
    (i j : I) (f : (U i).vb ⟶ᵥ (U j).vb) :
    (F.restrict U).map i j f = F.map (U i) (U j) f := rfl

namespace Hom

def data (e : F.Hom G) : F.data.Hom G.data := ⟨e.app, e.naturality⟩

theorem data_app (e : F.Hom G) (V : S.Obj) : e.data.app V = e.app V := rfl

def ofData (e : F.data.Hom G.data) : F.Hom G := ⟨e.app, e.naturality⟩

theorem ofData_app (e : F.data.Hom G.data) (V : S.Obj) :
    (ofData e).app V = e.app V := rfl

def restrict (e : F.Hom G) (U : I → S.Obj) :
    (F.restrict U).Hom (G.restrict U) :=
  e.data.restrict U

theorem restrict_app (e : F.Hom G) (U : I → S.Obj) (i : I) :
    (e.restrict U).app i = e.app (U i) := rfl

end Hom

namespace Iso

def data (e : F.Iso G) : F.data.Iso G.data := ⟨e.app, e.naturality⟩

theorem data_app (e : F.Iso G) (V : S.Obj) : e.data.app V = e.app V := rfl

def ofData (e : F.data.Iso G.data) : F.Iso G := ⟨e.app, e.naturality⟩

theorem ofData_app (e : F.data.Iso G.data) (V : S.Obj) :
    (ofData e).app V = e.app V := rfl

def restrict (e : F.Iso G) (U : I → S.Obj) :
    (F.restrict U).Iso (G.restrict U) :=
  e.data.restrict U

theorem restrict_app (e : F.Iso G) (U : I → S.Obj) (i : I) :
    (e.restrict U).app i = e.app (U i) := rfl

end Iso

end LexMod

end OAI.NumberTheory.BSD
