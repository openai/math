module

public import OAI.NumberTheory.BSD.Cat.FunDefs

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C05

universe u v

-- Separate universes: labels need not be as small as vertices.
set_option linter.checkUnivs false in
/-- Shape of diagrams with commutative label law. -/
structure Shape where
  Vtx : Type u
  Lbl : Type v
  [monoid : CommMonoid Lbl]
  Has : Vtx → Lbl → Vtx → Prop
  has_one (i) : Has i 1 i
  has_mul {i j k a b} : Has i a j → Has j b k → Has i (a * b) k

attribute [instance] Shape.monoid

namespace Shape

/-- Shape maps with new label depending only on the old label. -/
@[ext] structure Hom (P : Shape) (Q : Shape) where
  vtx : P.Vtx → Q.Vtx
  lbl : P.Lbl →* Q.Lbl
  has {i j a} : P.Has i a j → Q.Has (vtx i) (lbl a) (vtx j)

variable {P : Shape} {Q : Shape} {R : Shape}

@[implicit_reducible] def id (P : Shape) : P.Hom P where
  vtx := _root_.id
  lbl := .id _
  has h := h

@[implicit_reducible] def Hom.comp (g : Q.Hom R) (f : P.Hom Q) : P.Hom R where
  vtx i := g.vtx (f.vtx i)
  lbl := g.lbl.comp f.lbl
  has h := g.has (f.has h)

@[implicit_reducible] def prod (P : Shape) (Q : Shape) : Shape where
  Vtx := P.Vtx × Q.Vtx
  Lbl := P.Lbl × Q.Lbl
  Has i a j := P.Has i.1 a.1 j.1 ∧ Q.Has i.2 a.2 j.2
  has_one _ := ⟨P.has_one _, Q.has_one _⟩
  has_mul h k := ⟨P.has_mul h.1 k.1, Q.has_mul h.2 k.2⟩

@[implicit_reducible] def fst (P : Shape) (Q : Shape) : (P.prod Q).Hom P where
  vtx i := i.1
  lbl := .fst _ _
  has h := h.1

@[implicit_reducible] def snd (P : Shape) (Q : Shape) : (P.prod Q).Hom Q where
  vtx i := i.2
  lbl := .snd _ _
  has h := h.2

@[implicit_reducible] def Hom.prod (f : P.Hom Q) (g : P.Hom R) : P.Hom (Q.prod R) where
  vtx i := (f.vtx i, g.vtx i)
  lbl := f.lbl.prod g.lbl
  has h := ⟨f.has h, g.has h⟩

@[implicit_reducible] def const (P : Shape) (Q : Shape) (i : Q.Vtx) : P.Hom Q where
  vtx _ := i
  lbl := 1
  has _ := Q.has_one i

@[implicit_reducible] def sub (P : Shape) (ok : P.Vtx → Prop) : Shape where
  Vtx := Subtype ok
  Lbl := P.Lbl
  Has i a j := P.Has i.val a j.val
  has_one _ := P.has_one _
  has_mul := P.has_mul

@[implicit_reducible] def incl (P : Shape) (ok : P.Vtx → Prop) : (P.sub ok).Hom P where
  vtx i := i.1
  lbl := .id _
  has h := h

end Shape

structure Rep (Q : Shape) (C : Stage) where
  obj : Q.Vtx → C.Obj
  map {i j} (a) (h : Q.Has i a j) : obj i ⟶ₒ obj j
  map_one (i) : map 1 (Q.has_one i) = (obj i).id
  map_mul {i j k a b} (h : Q.Has i a j) (g : Q.Has j b k) :
    map (a * b) (Q.has_mul h g) = (map b g).comp (map a h)

attribute [simp] Rep.map_one

variable {P : Shape} {Q : Shape} {C C' : Stage}

namespace Rep

@[ext] structure Hom (D E : Rep Q C) where
  app i : D.obj i ⟶ₒ E.obj i
  naturality {i j} (a) (h : Q.Has i a j) :
    (app j).comp (D.map a h) = (E.map a h).comp (app i)

@[ext] structure Iso (D E : Rep Q C) where
  app i : D.obj i ≅ₒ E.obj i
  naturality {i j} (a) (h : Q.Has i a j) :
    (app j).hom.comp (D.map a h) = (E.map a h).comp (app i).hom

@[ext] structure Cut (D : Rep Q C) where
  app i : (D.obj i).Cut
  closed {i j} (a) (h : Q.Has i a j) : (D.map a h).map (app i) ≤ app j

end Rep

scoped infixr:25 " ⟶ᵣ " => Rep.Hom
scoped infix:25 " ≅ᵣ " => Rep.Iso

namespace Rep

variable {D E F : Rep Q C}

theorem map_eq (D : Rep Q C) {i j a b} {h : Q.Has i a j} {g : Q.Has i b j} (e : a = b) :
    D.map a h = D.map b g := by subst e; rfl

theorem Hom.naturality_apply (φ : D ⟶ᵣ E) {i j} (a) (h : Q.Has i a j) (x : D.obj i) :
    φ.app j (D.map a h x) = E.map a h (φ.app i x) :=
  DFunLike.congr_fun (φ.naturality a h) x

def id (D : Rep Q C) : D ⟶ᵣ D where
  app i := (D.obj i).id
  naturality _ _ := rfl

def Hom.comp (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) : D ⟶ᵣ F where
  app i := (ψ.app i).comp (φ.app i)
  naturality _ _ := by
    ext x
    simp only [Stage.Obj.Hom.comp_apply, naturality_apply]

def Iso.hom (e : D ≅ᵣ E) : D ⟶ᵣ E where
  app i := (e.app i).hom
  naturality := e.naturality

theorem Iso.naturality_apply (e : D ≅ᵣ E) {i j} (a) (h : Q.Has i a j) (x : D.obj i) :
    e.app j (D.map a h x) = E.map a h (e.app i x) :=
  e.hom.naturality_apply a h x

def Iso.refl (D : Rep Q C) : D ≅ᵣ D where
  app _ := .refl _
  naturality _ _ := rfl

def Iso.trans (e : D ≅ᵣ E) (f : E ≅ᵣ F) : D ≅ᵣ F where
  app i := (e.app i).trans (f.app i)
  naturality := (f.hom.comp e.hom).naturality

def Iso.symm (e : D ≅ᵣ E) : E ≅ᵣ D where
  app i := (e.app i).symm
  naturality {i j} a h := by
    ext x
    apply (e.app j).injective
    simp only [Stage.Obj.Hom.comp_apply, Stage.Obj.Iso.hom_apply,
      Stage.Obj.Iso.apply_symm_apply, naturality_apply]

namespace Hom
def Injective (φ : D ⟶ᵣ E) : Prop := ∀ i, Function.Injective (φ.app i)
def Surjective (φ : D ⟶ᵣ E) : Prop := ∀ i, Function.Surjective (φ.app i)
def Bijective (φ : D ⟶ᵣ E) : Prop := ∀ i, Function.Bijective (φ.app i)

variable (φ : D ⟶ᵣ E) (ψ : E ⟶ᵣ F)

def Exact : Prop := ∀ i, (φ.app i).Exact (ψ.app i)
def LExact : Prop := ∀ i, (φ.app i).LExact (ψ.app i)
def RExact : Prop := ∀ i, (φ.app i).RExact (ψ.app i)
def Short : Prop := ∀ i, (φ.app i).Short (ψ.app i)

def iso (h : φ.Bijective) : D ≅ᵣ E where
  app i := ⟨φ.app i, h i⟩
  naturality := φ.naturality
end Hom

/-- Reindex through shape map. -/
@[implicit_reducible]
def pre (D : Rep Q C) (p : P.Hom Q) : Rep P C where
  obj i := D.obj (p.vtx i)
  map a h := D.map (p.lbl a) (p.has h)
  map_one i := (D.map_eq (_root_.map_one p.lbl)).trans (D.map_one (p.vtx i))
  map_mul {_ _ _ a b} h g :=
    (D.map_eq (p.lbl.map_mul a b)).trans (D.map_mul (p.has h) (p.has g))

def Hom.pre (φ : D ⟶ᵣ E) (p : P.Hom Q) : D.pre p ⟶ᵣ E.pre p where
  app i := φ.app (p.vtx i)
  naturality _ h := φ.naturality _ (p.has h)

def Iso.pre (e : D ≅ᵣ E) (p : P.Hom Q) : D.pre p ≅ᵣ E.pre p where
  app i := e.app (p.vtx i)
  naturality _ h := e.naturality _ (p.has h)

@[implicit_reducible]
def Cut.pre (U : D.Cut) (p : P.Hom Q) : (D.pre p).Cut where
  app i := U.app (p.vtx i)
  closed _ h := U.closed _ (p.has h)

/-- Apply an additive functor. -/
@[implicit_reducible]
def post (D : Rep Q C) (G : C.AddFun C') : Rep Q C' where
  obj i := G.obj (D.obj i)
  map a h := G.map (D.map a h)
  map_one _ := by rw [D.map_one, G.map_id]
  map_mul h g := by rw [D.map_mul h g, G.map_comp]

def Hom.post (φ : D ⟶ᵣ E) (G : C.AddFun C') : D.post G ⟶ᵣ E.post G where
  app i := G.map (φ.app i)
  naturality {i j} a h := by
    change (G.map (φ.app j)).comp (G.map _) = (G.map _).comp (G.map _)
    rw [← G.map_comp, ← G.map_comp, φ.naturality a h]

end Rep

end OAI.NumberTheory.BSD.C05
