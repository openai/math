module

public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Order.Group.Defs

/-! # Saturated natural transformations

A homogeneous arrow of degree d on diagrams over an ordered group T is a natural
transformation from F to G(· + d). For computations with composites, enlarging the
degree, etc., we carry along all its values on pairs `(x, y)` with `x + d ≤ y`. We call
transformations presented in this way saturated natural transformations.

This file gives definitions and computation rules on components.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}

/-- A saturated natural transformation of degree `d`. -/
structure Sat (F G : T ⥤ C) (d : T) where
  app (x y : T) (h : x + d ≤ y) : F.obj x ⟶ G.obj y
  pre {x y z : T} (g : x ⟶ y) (h : y + d ≤ z) :
    F.map g ≫ app y z h = app x z ((add_le_add_left g.le _).trans h)
  post {x y z : T} (h : x + d ≤ y) (g : y ⟶ z) :
    app x y h ≫ G.map g = app x z (h.trans g.le)

namespace Sat

attribute [reassoc (attr := simp)] pre post

@[ext]
lemma ext {f g : Sat F G d}
    (h : ∀ x y e, f.app x y e = g.app x y e) : f = g := by
  cases f
  cases g
  congr
  funext
  exact h _ _ _

/-- To check equality, it is enough to evaluate on pairs x, x + d. -/
lemma ext' {f g : Sat F G d}
    (h : ∀ x, f.app x (x + d) le_rfl = g.app x (x + d) le_rfl) : f = g := by
  apply ext
  intro x y e
  rw [← f.post (le_refl _) (homOfLE e), h, g.post]

/-- Relax the degree bound. -/
@[simps]
def relax (f : Sat F G d) (h : d ≤ e) : Sat F G e where
  app x y e := f.app x y ((add_le_add_right h _).trans e)
  pre _ _ := f.pre _ _
  post _ _ := f.post _ _

/-- Identity. -/
@[simps]
def id (F : T ⥤ C) : Sat F F 0 where
  app x y e := F.map (homOfLE <| by simpa using e)
  pre _ _ := (F.map_comp ..).symm
  post _ _ := (F.map_comp ..).symm

/-- Vertical composition, in diagrammatic order: first `f`, then `g`. -/
def comp (f : Sat F G d) (g : Sat G H e) : Sat F H (d + e) where
  app x y h := f.app x (x + d) le_rfl ≫ g.app (x + d) y (by rwa [add_assoc])
  pre {x y z} a h := by
    rw [f.pre_assoc, ← f.post_assoc (le_refl _) (homOfLE (add_le_add_left a.le _)), g.pre]
  post _ _ := by rw [Category.assoc, g.post]

/-- Evaluate a composite via any intermediate grade. -/
@[reassoc]
lemma comp_app (f : Sat F G d) (g : Sat G H e) {x y z : T}
    (h₁ : x + d ≤ y) (h₂ : y + e ≤ z) {h} :
    (f.comp g).app x z h = f.app x y h₁ ≫ g.app y z h₂ := by
  rw [← f.post_assoc (le_refl _) (homOfLE h₁), g.pre]
  rfl

@[simp, reassoc]
lemma comp_app' (f : Sat F G d) (g : Sat G H e) (x y : T) (h) :
    (f.comp g).app x y h =
      f.app x (x + d) le_rfl ≫ g.app (x + d) y (by rwa [add_assoc]) := rfl

/-- Pre-whiskering by a natural transformation (without changing degree). -/
@[simps]
def prepend (f : Sat F G d) (g : H ⟶ F) : Sat H G d where
  app x y h := g.app x ≫ f.app x y h
  pre _ _ := by rw [g.naturality_assoc, f.pre]
  post _ _ := by rw [Category.assoc, f.post]

/-- Post-whiskering by a natural transformation (without changing degree). -/
@[simps]
def append (f : Sat F G d) (g : G ⟶ H) : Sat F H d where
  app x y h := f.app x y h ≫ g.app y
  pre _ _ := by rw [f.pre_assoc]
  post _ _ := by rw [Category.assoc, ← g.naturality, f.post_assoc]

/-- Regard a natural transformation as a degree-zero Sat. -/
@[simps!]
def ofNat (f : F ⟶ G) : Sat F G 0 :=
  (id G).prepend f

/-- Unsaturate a degree-zero arrow. -/
@[simps]
def nat (f : Sat F G 0) : F ⟶ G where
  app x := f.app x x (by simp)
  naturality _ _ _ := by rw [f.pre, f.post]

@[simp]
lemma ofNat_nat (f : Sat F G 0) : ofNat f.nat = f := by
  ext x y h
  exact f.post (by simp) (homOfLE <| by simpa using h)

@[simp]
lemma nat_ofNat (f : F ⟶ G) : (ofNat f).nat = f := by
  ext
  simp

/-- Translation by the degree. -/
@[simps]
def translate (d : T) : T ⥤ T where
  obj x := x + d
  map f := homOfLE (add_le_add_left f.le _)

section -- functor-composition defeq
set_option backward.isDefEq.respectTransparency false

/-- Unsaturate, as a natural transformation into the translated diagram. -/
@[simps]
def asNat (f : Sat F G d) : F ⟶ translate d ⋙ G where
  app x := f.app x _ le_rfl
  naturality _ _ _ := by rw [f.pre, Functor.comp_map, f.post]

/-- Saturate a natural transformation into the translated diagram. -/
@[simps]
def ofAsNat (f : F ⟶ translate d ⋙ G) : Sat F G d where
  app x _ h := f.app x ≫ G.map (homOfLE h)
  pre _ _ := by rw [f.naturality_assoc, Functor.comp_map, ← G.map_comp]; rfl
  post _ _ := by rw [Category.assoc, ← G.map_comp]; rfl

@[simp]
lemma ofAsNat_asNat (f : Sat F G d) : ofAsNat f.asNat = f := by
  ext x y h
  exact f.post (le_refl _) (homOfLE h)

@[simp]
lemma asNat_ofAsNat (f : F ⟶ translate d ⋙ G) : (ofAsNat f).asNat = f := by
  ext
  simp

/-- Apply a functor to a Sat. -/
@[simps]
def map {D : Type*} [Category* D] (f : Sat F G d) (B : C ⥤ D) :
    Sat (F ⋙ B) (G ⋙ B) d where
  app x y h := B.map (f.app x y h)
  pre _ _ := by rw [Functor.comp_map, ← B.map_comp, f.pre]
  post _ _ := by rw [Functor.comp_map, ← B.map_comp, f.post]

/-- Reindex both sides (possibly asymmetrically). -/
@[simps]
def reindex₂ {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {e : U} (f : Sat F G d) (i j : U ⥤ T)
    (h : ∀ x, i.obj x + d ≤ j.obj (x + e)) :
    Sat (i ⋙ F) (j ⋙ G) e where
  app x y a := f.app (i.obj x) (j.obj y) ((h x).trans (j.monotone a))
  pre g _ := f.pre (i.map g) _
  post _ g := f.post _ (j.map g)

/-- Reindex. -/
@[simps!]
def reindex {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {e : U} (f : Sat F G d) (i : U ⥤ T)
    (h : ∀ x, i.obj x + d ≤ i.obj (x + e)) :
    Sat (i ⋙ F) (i ⋙ G) e := f.reindex₂ i i h

end

instance [HasZeroMorphisms C] : Zero (Sat F G d) where
  zero := {
    app := fun _ _ _ => 0
    pre := by simp
    post := by simp }

@[simp]
lemma zero_app [HasZeroMorphisms C] (x y : T) (h) : (0 : Sat F G d).app x y h = 0 :=
  rfl

open Preadditive

variable [Preadditive C]

instance : Add (Sat F G d) where
  add f g := {
    app := fun x y h => f.app x y h + g.app x y h
    pre _ _ := by simp only [comp_add, pre]
    post _ _ := by simp only [add_comp, post] }

@[simp]
lemma add_app (f g : Sat F G d) (x y : T) (h) :
    (f + g).app x y h = f.app x y h + g.app x y h := rfl

instance : Neg (Sat F G d) where
  neg f := {
    app := fun x y h => -f.app x y h
    pre _ _ := by simp only [comp_neg, pre]
    post _ _ := by simp only [neg_comp, post] }

@[simp]
lemma neg_app (f : Sat F G d) (x y : T) (h) :
    (-f).app x y h = -f.app x y h := rfl

instance : Sub (Sat F G d) where
  sub f g := {
    app := fun x y h => f.app x y h - g.app x y h
    pre _ _ := by simp only [comp_sub, pre]
    post _ _ := by simp only [sub_comp, post] }

@[simp]
lemma sub_app (f g : Sat F G d) (x y : T) (h) :
    (f - g).app x y h = f.app x y h - g.app x y h := rfl

instance : SMul ℕ (Sat F G d) where
  smul n f := {
    app := fun x y h => n • f.app x y h
    pre _ _ := by simp only [comp_nsmul, pre]
    post _ _ := by simp only [nsmul_comp, post] }

@[simp]
lemma nsmul_app (n : ℕ) (f : Sat F G d) (x y : T) (h) :
    (n • f).app x y h = n • f.app x y h := rfl

instance : SMul ℤ (Sat F G d) where
  smul n f := {
    app := fun x y h => n • f.app x y h
    pre _ _ := by simp only [comp_zsmul, pre]
    post _ _ := by simp only [zsmul_comp, post] }

@[simp]
lemma zsmul_app (n : ℤ) (f : Sat F G d) (x y : T) (h) :
    (n • f).app x y h = n • f.app x y h := rfl

instance : AddCommGroup (Sat F G d) :=
  Function.Injective.addCommGroup asNat
    (Function.LeftInverse.injective ofAsNat_asNat)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Evaluation, as a homomorphism. -/
@[simps]
def appHom (x y : T) (h : x + d ≤ y) : Sat F G d →+ (F.obj x ⟶ G.obj y) where
  toFun f := f.app x y h
  map_add' _ _ := rfl
  map_zero' := rfl

@[simp]
lemma sum_app {ι : Type*} (s : Finset ι) (f : ι → Sat F G d) (x y : T) (h) :
    (∑ i ∈ s, f i).app x y h = ∑ i ∈ s, (f i).app x y h :=
  map_sum (appHom x y h) f s

end Sat

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
