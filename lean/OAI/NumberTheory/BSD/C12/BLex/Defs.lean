module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.C03.Zero

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage AG

/-- A left exact section functor with values in arithmetic bundles. -/
structure BLex (S : LexChart) (A : AC) where
  over : LexMod S A.C
  gen : LexMod S A.G
  link : LexMod.Link A.η over gen
  free : ∀ U, TF (over.obj U)

namespace BLex
variable {S : LexChart} {A : AC}

section core
variable (F : BLex S A)

@[implicit_reducible] def obj (U : S.Obj) : A.Bundle where
  obj := F.over.obj U
  fiber := F.gen.obj U
  link := ⟨F.link.app U⟩
  free := F.free U

def map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) : F.obj U ⟶ᵦ F.obj V where
  obj := F.over.map U V f
  fiber := F.gen.map U V f
  comm := by
    refine Obj.Hom.ext fun x =>
      (F.link.naturality_apply U V f ((F.link.app U).symm x)).trans ?_
    exact congrArg _ ((F.link.app U).apply_symm_apply x)

@[acproj] theorem obj_obj (U : S.Obj) : (F.obj U).obj = F.over.obj U := rfl
@[acproj] theorem obj_fiber (U : S.Obj) : (F.obj U).fiber = F.gen.obj U := rfl
theorem obj_link (U : S.Obj) : (F.obj U).link = F.link.link U := rfl

@[simp] theorem map_obj (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.map U V f).obj = F.over.map U V f := rfl

@[simp] theorem map_fiber (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.map U V f).fiber = F.gen.map U V f := rfl

@[simp] theorem map_id (U : S.Obj) : F.map U U U.vb.id = (F.obj U).id :=
  AC.Bundle.Hom.ext (F.over.map_id U)

theorem map_comp (U V W : S.Obj) (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) :
    F.map U W (g.comp f) = F.map V W g ∘ᵦ F.map U V f :=
  AC.Bundle.Hom.ext (F.over.map_comp U V W g f)

@[simp] theorem map_add (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    F.map U V (f + g) = F.map U V f + F.map U V g :=
  AC.Bundle.Hom.ext (F.over.map_add U V f g)

abbrev «on» (V : VB S.X) : A.Bundle := F.obj (.ofVB V)
abbrev sec (L : Line S.X) : A.Bundle := F.on L.vb
abbrev base : A.Bundle := F.sec 0

variable {V W Y : VB S.X}

def hom (f : V ⟶ᵥ W) : F.on V ⟶ᵦ F.on W := F.map _ _ f

@[simp] theorem hom_obj (f : V ⟶ᵥ W) : (F.hom f).obj = F.over.hom f := rfl
@[simp] theorem hom_fiber (f : V ⟶ᵥ W) : (F.hom f).fiber = F.gen.hom f := rfl

@[simp] theorem hom_id (V : VB S.X) : F.hom V.id = (F.on V).id :=
  F.map_id _

@[simp] theorem hom_comp (g : W ⟶ᵥ Y) (f : V ⟶ᵥ W) :
    F.hom (g.comp f) = F.hom g ∘ᵦ F.hom f :=
  F.map_comp (.ofVB V) (.ofVB W) (.ofVB Y) g f

@[simp] theorem hom_add (f g : V ⟶ᵥ W) :
    F.hom (f + g) = F.hom f + F.hom g :=
  F.map_add _ _ _ _

abbrev Acyclic (V : VB S.X) : Prop := F.over.Acyclic V
abbrev Exact : Prop := F.over.Exact

structure Hom (G : BLex S A) where
  over : F.over.Hom G.over
  gen : F.gen.Hom G.gen
  comm (U : S.Obj) : (F.obj U).link.relHom (G.obj U).link (over.app U) (gen.app U)

structure Iso (G : BLex S A) where
  over : F.over.Iso G.over
  gen : F.gen.Iso G.gen
  comm (U : S.Obj) : (F.obj U).link.relIso (G.obj U).link (over.app U) (gen.app U)

end core

variable {F G H : BLex S A}

theorem Acyclic.over {V : VB S.X} (h : F.Acyclic V) : F.over.Acyclic V := h
theorem Exact.over (h : F.Exact) : F.over.Exact := h
theorem Exact.acyclic (h : F.Exact) (V : VB S.X) : F.Acyclic V := h V

namespace Hom
variable (t : F.Hom G)

def app (U : S.Obj) : F.obj U ⟶ᵦ G.obj U :=
  ⟨t.over.app U, t.gen.app U, t.comm U⟩

@[simp] theorem app_obj (U : S.Obj) : (t.app U).obj = t.over.app U := rfl
@[simp] theorem app_fiber (U : S.Obj) : (t.app U).fiber = t.gen.app U := rfl

abbrev «on» (V : VB S.X) : F.on V ⟶ᵦ G.on V := t.app (.ofVB V)
abbrev base : F.base ⟶ᵦ G.base := t.on _

theorem naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    t.app V ∘ᵦ F.map U V f = G.map U V f ∘ᵦ t.app U :=
  AC.Bundle.Hom.ext (t.over.naturality U V f)

theorem naturality_hom {V W : VB S.X} (f : V ⟶ᵥ W) :
    t.on W ∘ᵦ F.hom f = G.hom f ∘ᵦ t.on V :=
  t.naturality (.ofVB V) (.ofVB W) f

@[ext] theorem ext {f g : F.Hom G} (h : f.over = g.over) : f = g := by
  have h' : f.gen = g.gen := LexMod.Hom.ext fun U => by
    have : f.app U = g.app U := AC.Bundle.Hom.ext (congrArg (·.app U) h)
    exact congrArg AC.Bundle.Hom.fiber this
  cases f; cases g; cases h; cases h'; rfl

theorem ext_app {f g : F.Hom G} (h : ∀ U, f.app U = g.app U) : f = g :=
  ext (LexMod.Hom.ext fun U => congrArg AC.Bundle.Hom.obj (h U))

def comp (t : G.Hom H) (s : F.Hom G) : F.Hom H where
  over := t.over.comp s.over
  gen := t.gen.comp s.gen
  comm U := (t.app U ∘ᵦ s.app U).comm

@[simp] theorem comp_over (t : G.Hom H) (s : F.Hom G) :
    (t.comp s).over = t.over.comp s.over := rfl
@[simp] theorem comp_gen (t : G.Hom H) (s : F.Hom G) :
    (t.comp s).gen = t.gen.comp s.gen := rfl
@[simp] theorem comp_app (t : G.Hom H) (s : F.Hom G) (U : S.Obj) :
    (t.comp s).app U = t.app U ∘ᵦ s.app U := rfl

instance : Zero (F.Hom G) :=
  ⟨⟨0, 0, fun U => (0 : F.obj U ⟶ᵦ G.obj U).comm⟩⟩

@[simp] theorem zero_over : (0 : F.Hom G).over = 0 := rfl
@[simp] theorem zero_gen : (0 : F.Hom G).gen = 0 := rfl
@[simp] theorem zero_app (U : S.Obj) : (0 : F.Hom G).app U = 0 := rfl

end Hom

protected def id (F : BLex S A) : F.Hom F :=
  ⟨F.over.id, F.gen.id, fun U => (F.obj U).id.comm⟩

@[simp] theorem id_over : F.id.over = F.over.id := rfl
@[simp] theorem id_gen : F.id.gen = F.gen.id := rfl
@[simp] theorem id_app (U : S.Obj) : F.id.app U = (F.obj U).id := rfl

namespace Iso
variable (e : F.Iso G)

def app (U : S.Obj) : F.obj U ≅ᵦ G.obj U :=
  ⟨e.over.app U, e.gen.app U, e.comm U⟩

@[simp] theorem app_obj (U : S.Obj) : (e.app U).obj = e.over.app U := rfl
@[simp] theorem app_fiber (U : S.Obj) : (e.app U).fiber = e.gen.app U := rfl

abbrev «on» (V : VB S.X) : F.on V ≅ᵦ G.on V := e.app (.ofVB V)
abbrev base : F.base ≅ᵦ G.base := e.on _

theorem naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (e.app V).hom ∘ᵦ F.map U V f = G.map U V f ∘ᵦ (e.app U).hom :=
  AC.Bundle.Hom.ext (e.over.naturality U V f)

theorem naturality_hom {V W : VB S.X} (f : V ⟶ᵥ W) :
    (e.on W).hom ∘ᵦ F.hom f = G.hom f ∘ᵦ (e.on V).hom :=
  e.naturality (.ofVB V) (.ofVB W) f

@[ext] theorem ext {f g : F.Iso G} (h : f.over = g.over) : f = g := by
  have h' : f.gen = g.gen := LexMod.Iso.ext fun U => by
    have : f.app U = g.app U := AC.Bundle.Iso.ext (congrArg (·.app U) h)
    exact congrArg AC.Bundle.Iso.fiber this
  cases f; cases g; cases h; cases h'; rfl

theorem ext_app {f g : F.Iso G} (h : ∀ U, f.app U = g.app U) : f = g :=
  ext (LexMod.Iso.ext fun U => congrArg AC.Bundle.Iso.obj (h U))

def hom : F.Hom G := ⟨e.over.hom, e.gen.hom, e.comm⟩

@[simp] theorem hom_over : e.hom.over = e.over.hom := rfl
@[simp] theorem hom_gen : e.hom.gen = e.gen.hom := rfl
@[simp] theorem hom_app (U : S.Obj) : e.hom.app U = (e.app U).hom := rfl

def refl (F : BLex S A) : F.Iso F :=
  ⟨.refl _, .refl _, F.id.comm⟩

@[simp] theorem refl_over : (refl F).over = .refl _ := rfl
@[simp] theorem refl_gen : (refl F).gen = .refl _ := rfl
@[simp] theorem refl_app (U : S.Obj) : (refl F).app U = .refl _ := rfl

def symm : G.Iso F :=
  ⟨e.over.symm, e.gen.symm, fun U => (e.app U).symm.comm⟩

@[simp] theorem symm_over : e.symm.over = e.over.symm := rfl
@[simp] theorem symm_gen : e.symm.gen = e.gen.symm := rfl
@[simp] theorem symm_app (U : S.Obj) : e.symm.app U = (e.app U).symm := rfl

variable (e' : G.Iso H)

def trans : F.Iso H :=
  ⟨e.over.trans e'.over, e.gen.trans e'.gen, (e'.hom.comp e.hom).comm⟩

@[simp] theorem trans_over : (e.trans e').over = e.over.trans e'.over := rfl
@[simp] theorem trans_gen : (e.trans e').gen = e.gen.trans e'.gen := rfl
@[simp] theorem trans_app (U : S.Obj) :
    (e.trans e').app U = (e.app U).trans (e'.app U) := rfl

end Iso

section ofOver

variable (A) (M : LexMod S A.C) (h : ∀ U, TF (M.obj U))

/-- Generic section functor by strict composition. -/
@[implicit_reducible] def ofOver (h : ∀ U, TF (M.obj U)) : BLex S A :=
  ⟨M, M.push A.η, ⟨fun U => (A.η.root (M.obj U)).iso, fun _ _ _ => rfl⟩, h⟩

@[acproj] theorem ofOver_over : (ofOver A M h).over = M := rfl
@[acproj] theorem ofOver_gen : (ofOver A M h).gen = M.push A.η := rfl
theorem ofOver_link : (ofOver A M h).link = .refl _ := rfl

theorem ofOver_obj (U : S.Obj) :
    (ofOver A M h).obj U = .mkObj A (M.obj U) (h U) := rfl

end ofOver

section transport
variable (F) {N : LexMod S A.G} (e : F.gen.Iso N)

/-- Change of generic fiber. -/
@[implicit_reducible] def transport (e : F.gen.Iso N) : BLex S A :=
  ⟨F.over, N,
    ⟨fun U => ((F.obj U).transport (e.app U)).link.iso, (F.link.trans e).naturality⟩, F.free⟩

@[acproj] theorem transport_over : (F.transport e).over = F.over := rfl
@[acproj] theorem transport_gen : (F.transport e).gen = N := rfl
theorem transport_link : (F.transport e).link = F.link.trans e := rfl

def transportIso : F.Iso (F.transport e) :=
  ⟨.refl _, e, fun U => ((F.obj U).transportIso (e.app U)).comm⟩

theorem transport_obj (U : S.Obj) :
    (F.transport e).obj U = (F.obj U).transport (e.app U) := rfl

@[simp] theorem transportIso_over : (F.transportIso e).over = .refl _ := rfl
@[simp] theorem transportIso_gen : (F.transportIso e).gen = e := rfl
@[simp] theorem transportIso_app (U : S.Obj) :
    (F.transportIso e).app U = (F.obj U).transportIso (e.app U) := rfl

end transport

section zero

instance : Zero (BLex S A) where
  zero := {
    over := 0
    gen := 0
    link := {
      app := fun _ => A.η.zeroLink.iso
      naturality := fun _ _ _ => Subsingleton.elim ..
    }
    free := fun _ => (0 : A.Bundle).free
  }

instance : Inhabited (BLex S A) := ⟨0⟩

@[acproj] theorem zero_over : (0 : BLex S A).over = 0 := rfl
@[acproj] theorem zero_gen : (0 : BLex S A).gen = 0 := rfl

theorem zero_obj (U : S.Obj) : (0 : BLex S A).obj U = 0 := rfl

@[simp] theorem zero_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (0 : BLex S A).map U V f = 0 := rfl

end zero

end BLex
end OAI.NumberTheory.BSD
