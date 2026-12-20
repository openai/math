module

public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C03.Form.Twist

/-!
# Tensoring BLex functors with objects

`F.tensLeft B`, `F.tensRight B`, etc mirroring LexMod,
both projections strict.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {S : LexChart} {A : AC} [A.Tensor]
  {F G H : BLex S A}

section tensLeft

variable (B : A.Bundle) {D E : A.Bundle}

section
variable (F)

@[implicit_reducible] def tensLeft : BLex S A where
  over := F.over.tensLeft B.obj
  gen := F.gen.tensLeft B.fiber
  link := ⟨fun U => (B ⊗ᵦ F.obj U).link.iso, (F.link.tensLeft B.link).naturality⟩
  free U := (B ⊗ᵦ F.obj U).free

@[acproj] theorem tensLeft_over : (F.tensLeft B).over = F.over.tensLeft B.obj := rfl
@[acproj] theorem tensLeft_gen : (F.tensLeft B).gen = F.gen.tensLeft B.fiber := rfl
theorem tensLeft_link : (F.tensLeft B).link = F.link.tensLeft B.link := rfl

theorem tensLeft_obj (U : S.Obj) :
    (F.tensLeft B).obj U = B ⊗ᵦ F.obj U := rfl

theorem tensLeft_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.tensLeft B).map U V f = B.id ⊗ₕᵦ F.map U V f := rfl

theorem tensLeft_hom {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.tensLeft B).hom f = B.id ⊗ₕᵦ F.hom f := rfl

end

theorem Acyclic.tensLeft {V : VB S.X} (h : F.Acyclic V) :
    (F.tensLeft B).Acyclic V :=
  h.over.tensLeft B.obj

theorem Exact.tensLeft (h : F.Exact) : (F.tensLeft B).Exact :=
  h.over.tensLeft B.obj

theorem IsLinear.tensLeft {K : Type} [CommRing K] [Over K S.X] {k : A.KLin K}
    (h : F.IsLinear k) : (F.tensLeft B).IsLinear k :=
  h.over.tensLeft B.obj

variable {B}

def Hom.tensLeft (t : F.Hom G) (g : B ⟶ᵦ D) : (F.tensLeft B).Hom (G.tensLeft D) where
  over := t.over.tensLeft g.obj
  gen := t.gen.tensLeft g.fiber
  comm U := (g ⊗ₕᵦ t.app U).comm

@[simp] theorem Hom.tensLeft_over (t : F.Hom G) (g : B ⟶ᵦ D) :
    (t.tensLeft g).over = t.over.tensLeft g.obj := rfl
@[simp] theorem Hom.tensLeft_gen (t : F.Hom G) (g : B ⟶ᵦ D) :
    (t.tensLeft g).gen = t.gen.tensLeft g.fiber := rfl
@[simp] theorem Hom.tensLeft_app (t : F.Hom G) (g : B ⟶ᵦ D) (U : S.Obj) :
    (t.tensLeft g).app U = g ⊗ₕᵦ t.app U := rfl

@[simp] theorem id_tensLeft_id :
    F.id.tensLeft B.id = (F.tensLeft B).id :=
  Hom.ext (LexMod.id_tensLeft_id (F := F.over) (X := B.obj))

theorem Hom.tensLeft_comp (s : G.Hom H) (t : F.Hom G) (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (s.comp t).tensLeft (g ∘ᵦ f) = (s.tensLeft g).comp (t.tensLeft f) :=
  Hom.ext (s.over.tensLeft_comp t.over g.obj f.obj)

def Iso.tensLeft (e : F.Iso G) (g : B ≅ᵦ D) : (F.tensLeft B).Iso (G.tensLeft D) where
  over := e.over.tensLeft g.obj
  gen := e.gen.tensLeft g.fiber
  comm := (e.hom.tensLeft g.hom).comm

@[simp] theorem Iso.tensLeft_over (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensLeft g).over = e.over.tensLeft g.obj := rfl
@[simp] theorem Iso.tensLeft_gen (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensLeft g).gen = e.gen.tensLeft g.fiber := rfl
@[simp] theorem Iso.tensLeft_app (e : F.Iso G) (g : B ≅ᵦ D) (U : S.Obj) :
    (e.tensLeft g).app U = g.tens (e.app U) := rfl

theorem Iso.tensLeft_hom (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensLeft g).hom = e.hom.tensLeft g.hom := rfl

variable (F)

def mapTensLeft (g : B ⟶ᵦ D) : (F.tensLeft B).Hom (F.tensLeft D) :=
  F.id.tensLeft g

@[simp] theorem mapTensLeft_over (g : B ⟶ᵦ D) :
    (F.mapTensLeft g).over = F.over.mapTensLeft g.obj := rfl

@[simp] theorem mapTensLeft_gen (g : B ⟶ᵦ D) :
    (F.mapTensLeft g).gen = F.gen.mapTensLeft g.fiber := rfl

@[simp] theorem mapTensLeft_app (g : B ⟶ᵦ D) (U : S.Obj) :
    (F.mapTensLeft g).app U = g ⊗ₕᵦ (F.obj U).id := rfl

@[simp] theorem mapTensLeft_id :
    F.mapTensLeft B.id = (F.tensLeft B).id := id_tensLeft_id

theorem mapTensLeft_comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    F.mapTensLeft (g ∘ᵦ f) = (F.mapTensLeft g).comp (F.mapTensLeft f) :=
  Hom.tensLeft_comp F.id F.id g f

def unitLeft : (F.tensLeft A.unit).Iso F where
  over := F.over.unitLeft
  gen := F.gen.unitLeft
  comm U := (F.obj U).unitLeft.comm

@[simp] theorem unitLeft_over : F.unitLeft.over = F.over.unitLeft := rfl
@[simp] theorem unitLeft_gen : F.unitLeft.gen = F.gen.unitLeft := rfl
@[simp] theorem unitLeft_app (U : S.Obj) : F.unitLeft.app U = (F.obj U).unitLeft := rfl

end tensLeft

section tensRight

variable (B : A.Bundle) {D E : A.Bundle}

section
variable (F)

@[implicit_reducible] def tensRight : BLex S A where
  over := F.over.tensRight B.obj
  gen := F.gen.tensRight B.fiber
  link := ⟨fun U => (F.obj U ⊗ᵦ B).link.iso, (F.link.tensRight B.link).naturality⟩
  free U := (F.obj U ⊗ᵦ B).free

@[acproj] theorem tensRight_over : (F.tensRight B).over = F.over.tensRight B.obj := rfl
@[acproj] theorem tensRight_gen : (F.tensRight B).gen = F.gen.tensRight B.fiber := rfl
theorem tensRight_link : (F.tensRight B).link = F.link.tensRight B.link := rfl

theorem tensRight_obj (U : S.Obj) :
    (F.tensRight B).obj U = F.obj U ⊗ᵦ B := rfl

theorem tensRight_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.tensRight B).map U V f = F.map U V f ⊗ₕᵦ B.id := rfl

theorem tensRight_hom {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.tensRight B).hom f = F.hom f ⊗ₕᵦ B.id := rfl

end

theorem Acyclic.tensRight {V : VB S.X} (h : F.Acyclic V) :
    (F.tensRight B).Acyclic V :=
  h.over.tensRight B.obj

theorem Exact.tensRight (h : F.Exact) : (F.tensRight B).Exact :=
  h.over.tensRight B.obj

theorem IsLinear.tensRight {K : Type} [CommRing K] [Over K S.X] {k : A.KLin K}
    (h : F.IsLinear k) : (F.tensRight B).IsLinear k :=
  h.over.tensRight B.obj

variable {B}

def Hom.tensRight (t : F.Hom G) (g : B ⟶ᵦ D) : (F.tensRight B).Hom (G.tensRight D) where
  over := t.over.tensRight g.obj
  gen := t.gen.tensRight g.fiber
  comm U := (t.app U ⊗ₕᵦ g).comm

@[simp] theorem Hom.tensRight_over (t : F.Hom G) (g : B ⟶ᵦ D) :
    (t.tensRight g).over = t.over.tensRight g.obj := rfl
@[simp] theorem Hom.tensRight_gen (t : F.Hom G) (g : B ⟶ᵦ D) :
    (t.tensRight g).gen = t.gen.tensRight g.fiber := rfl
@[simp] theorem Hom.tensRight_app (t : F.Hom G) (g : B ⟶ᵦ D) (U : S.Obj) :
    (t.tensRight g).app U = t.app U ⊗ₕᵦ g := rfl

@[simp] theorem id_tensRight_id :
    F.id.tensRight B.id = (F.tensRight B).id :=
  Hom.ext (LexMod.id_tensRight_id (F := F.over) (X := B.obj))

theorem Hom.tensRight_comp (s : G.Hom H) (t : F.Hom G) (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (s.comp t).tensRight (g ∘ᵦ f) = (s.tensRight g).comp (t.tensRight f) :=
  Hom.ext (s.over.tensRight_comp t.over g.obj f.obj)

def Iso.tensRight (e : F.Iso G) (g : B ≅ᵦ D) : (F.tensRight B).Iso (G.tensRight D) where
  over := e.over.tensRight g.obj
  gen := e.gen.tensRight g.fiber
  comm := (e.hom.tensRight g.hom).comm

@[simp] theorem Iso.tensRight_over (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensRight g).over = e.over.tensRight g.obj := rfl
@[simp] theorem Iso.tensRight_gen (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensRight g).gen = e.gen.tensRight g.fiber := rfl
@[simp] theorem Iso.tensRight_app (e : F.Iso G) (g : B ≅ᵦ D) (U : S.Obj) :
    (e.tensRight g).app U = (e.app U).tens g := rfl

theorem Iso.tensRight_hom (e : F.Iso G) (g : B ≅ᵦ D) :
    (e.tensRight g).hom = e.hom.tensRight g.hom := rfl

variable (F)

def mapTensRight (g : B ⟶ᵦ D) : (F.tensRight B).Hom (F.tensRight D) :=
  F.id.tensRight g

@[simp] theorem mapTensRight_over (g : B ⟶ᵦ D) :
    (F.mapTensRight g).over = F.over.mapTensRight g.obj := rfl

@[simp] theorem mapTensRight_gen (g : B ⟶ᵦ D) :
    (F.mapTensRight g).gen = F.gen.mapTensRight g.fiber := rfl

@[simp] theorem mapTensRight_app (g : B ⟶ᵦ D) (U : S.Obj) :
    (F.mapTensRight g).app U = (F.obj U).id ⊗ₕᵦ g := rfl

@[simp] theorem mapTensRight_id :
    F.mapTensRight B.id = (F.tensRight B).id := id_tensRight_id

theorem mapTensRight_comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    F.mapTensRight (g ∘ᵦ f) = (F.mapTensRight g).comp (F.mapTensRight f) :=
  Hom.tensRight_comp F.id F.id g f

def unitRight : (F.tensRight A.unit).Iso F where
  over := F.over.unitRight
  gen := F.gen.unitRight
  comm U := (F.obj U).unitRight.comm

@[simp] theorem unitRight_over : F.unitRight.over = F.over.unitRight := rfl
@[simp] theorem unitRight_gen : F.unitRight.gen = F.gen.unitRight := rfl
@[simp] theorem unitRight_app (U : S.Obj) : F.unitRight.app U = (F.obj U).unitRight := rfl

end tensRight

variable (F) (B D : A.Bundle)

def tensBraid : (F.tensLeft B).Iso (F.tensRight B) where
  over := F.over.tensBraid B.obj
  gen := F.gen.tensBraid B.fiber
  comm U := (B.braid (F.obj U)).comm

@[simp] theorem tensBraid_over :
    (F.tensBraid B).over = F.over.tensBraid B.obj := rfl
@[simp] theorem tensBraid_gen :
    (F.tensBraid B).gen = F.gen.tensBraid B.fiber := rfl
@[simp] theorem tensBraid_app (U : S.Obj) :
    (F.tensBraid B).app U = B.braid (F.obj U) := rfl

def assocLeft : (F.tensLeft (B ⊗ᵦ D)).Iso ((F.tensLeft D).tensLeft B) where
  over := F.over.assocLeft B.obj D.obj
  gen := F.gen.assocLeft B.fiber D.fiber
  comm U := (B.assoc D (F.obj U)).comm

@[simp] theorem assocLeft_over :
    (F.assocLeft B D).over = F.over.assocLeft B.obj D.obj := rfl
@[simp] theorem assocLeft_gen :
    (F.assocLeft B D).gen = F.gen.assocLeft B.fiber D.fiber := rfl
@[simp] theorem assocLeft_app (U : S.Obj) :
    (F.assocLeft B D).app U = B.assoc D (F.obj U) := rfl

def assocRight : ((F.tensRight B).tensRight D).Iso (F.tensRight (B ⊗ᵦ D)) where
  over := F.over.assocRight B.obj D.obj
  gen := F.gen.assocRight B.fiber D.fiber
  comm U := ((F.obj U).assoc B D).comm

@[simp] theorem assocRight_over :
    (F.assocRight B D).over = F.over.assocRight B.obj D.obj := rfl
@[simp] theorem assocRight_gen :
    (F.assocRight B D).gen = F.gen.assocRight B.fiber D.fiber := rfl
@[simp] theorem assocRight_app (U : S.Obj) :
    (F.assocRight B D).app U = (F.obj U).assoc B D := rfl

def assocMid : ((F.tensLeft B).tensRight D).Iso ((F.tensRight D).tensLeft B) where
  over := F.over.assocMid B.obj D.obj
  gen := F.gen.assocMid B.fiber D.fiber
  comm U := (B.assoc (F.obj U) D).comm

@[simp] theorem assocMid_over :
    (F.assocMid B D).over = F.over.assocMid B.obj D.obj := rfl
@[simp] theorem assocMid_gen :
    (F.assocMid B D).gen = F.gen.assocMid B.fiber D.fiber := rfl
@[simp] theorem assocMid_app (U : S.Obj) :
    (F.assocMid B D).app U = B.assoc (F.obj U) D := rfl

section tw
variable (L : A.Form A.G.unit)

/-- Twist by a form of the unit. -/
@[implicit_reducible] def tw : BLex S A where
  over := F.over.tensLeft L.bundle.obj
  gen := F.gen
  link := ⟨fun U => (L.tw (F.obj U)).link.iso,
    ((F.tensLeft L.bundle).link.trans F.gen.unitLeft).naturality⟩
  free := (F.tensLeft L.bundle).free

@[acproj] theorem tw_over : (F.tw L).over = F.over.tensLeft L.bundle.obj := rfl
@[acproj] theorem tw_gen : (F.tw L).gen = F.gen := rfl

theorem tw_obj (U : S.Obj) : (F.tw L).obj U = L.tw (F.obj U) := rfl

def twIso : (F.tensLeft L.bundle).Iso (F.tw L) :=
  (F.tensLeft L.bundle).transportIso F.gen.unitLeft

@[simp] theorem twIso_over : (F.twIso L).over = .refl _ := rfl
@[simp] theorem twIso_gen : (F.twIso L).gen = F.gen.unitLeft := rfl
@[simp] theorem twIso_app (U : S.Obj) :
    (F.twIso L).app U = L.twIso (F.obj U) := rfl

variable {F}

theorem Acyclic.tw {V : VB S.X} (h : F.Acyclic V) : (F.tw L).Acyclic V :=
  h.over.tensLeft L.bundle.obj

theorem Exact.tw (h : F.Exact) : (F.tw L).Exact :=
  h.over.tensLeft L.bundle.obj

theorem IsLinear.tw {K : Type} [CommRing K] [Over K S.X] {k : A.KLin K}
    (h : F.IsLinear k) : (F.tw L).IsLinear k :=
  h.over.tensLeft L.bundle.obj

def Hom.tw (t : F.Hom G) : (F.tw L).Hom (G.tw L) where
  over := t.over.tensLeft L.bundle.obj.id
  gen := t.gen
  comm U := by
    apply (AddFun.Link.relHom_iff_sq _ _ _ _).mpr
    exact ((t.tensLeft L.bundle.id).comm U).sq.vert ⟨Obj.unitLeft_nat (t.gen.app U)⟩

@[simp] theorem Hom.tw_over (t : F.Hom G) :
    (t.tw L).over = t.over.tensLeft L.bundle.obj.id := rfl
@[simp] theorem Hom.tw_gen (t : F.Hom G) : (t.tw L).gen = t.gen := rfl

def Iso.tw (e : F.Iso G) : (F.tw L).Iso (G.tw L) where
  over := e.over.tensLeft (.refl _)
  gen := e.gen
  comm := (e.hom.tw L).comm

@[simp] theorem Iso.tw_over (e : F.Iso G) :
    (e.tw L).over = e.over.tensLeft (.refl _) := rfl
@[simp] theorem Iso.tw_gen (e : F.Iso G) : (e.tw L).gen = e.gen := rfl
theorem Iso.tw_hom (e : F.Iso G) : (e.tw L).hom = e.hom.tw L := rfl

end tw

section line

variable {K : Type} [CommRing K] [Over K S.X]

/-- A linear, exact elliptic family with base neutral of rank one. -/
structure IsLine (F : BLex S A) (k : A.KLin K) : Prop where
  linear : F.IsLinear k
  exact : F.Exact
  rank : F.base.rank = 1
  neutral : F.base.Neutral

variable {F} {k : A.KLin K}

theorem IsLine.mass (h : F.IsLine k) : F.base.mass = 0 :=
  h.neutral.1.trans (zero_mul _)

theorem IsLine.rank_pos (h : F.IsLine k) : 0 < F.base.rank :=
  h.rank.symm ▸ zero_lt_one

end line
end OAI.NumberTheory.BSD.BLex
