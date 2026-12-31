module

public import OAI.NumberTheory.Langlands.AG.BComplex.Homology
public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Diagrams of complexes

Used in the proof of weak K theory. We work on a small-per-fibre
indexing shape ("mesh") over test rings. Everything is elementary;
we do *not* identify diagrams with actual derived objects.
-/
@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]

/-- Indexing shape for diagrams. -/
structure Mesh (k : Type) [CommRing k] where
  pt : CommAlgCat.{0} k → Type
  arr {A B} (φ : A ⟶ B) (x : pt A) (y : pt B) : Type
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} :
    arr φ x y → arr ψ y z → arr (φ ≫ ψ) x z

namespace Mesh
open BComplex

structure Map (X Y : Mesh k) where
  app {A} : X.pt A → Y.pt A
  arr {A B} {φ : A ⟶ B} {x y} : X.arr φ x y → Y.arr φ (app x) (app y)
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} (a : X.arr φ x y) (b : X.arr ψ y z) :
    arr (X.comp a b) = Y.comp (arr a) (arr b)

abbrev ring {A B : CommAlgCat.{0} k} (φ : A ⟶ B) := φ.hom.toRingHom

/-- Diagram of modules -/
structure MD (X : Mesh k) where
  obj {A} (x : X.pt A) : ModuleCat.{0} A
  map {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) : obj x →ₛₗ[ring φ] obj y
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} (a : X.arr φ x y) (b : X.arr ψ y z) (v) :
    map b (map a v) = map (X.comp a b) v

/-- Diagram of complexes -/
structure CD (X : Mesh k) where
  obj {A} (x : X.pt A) : BComplex A
  map {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) :
    BComplex.Map (ring φ) (obj x) (obj y)
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} (a : X.arr φ x y) (b : X.arr ψ y z) :
    (map b).comp (map a) ≈ₕ map (X.comp a b)

variable {X Y Z : Mesh k} {M N : MD X} {P Q R S : CD X}

namespace MD

@[ext]
structure Hom (M N : MD X) where
  app {A} (x : X.pt A) : M.obj x →ₗ[A] N.obj x
  nat {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) (v) :
    N.map a (app x v) = app y (M.map a v)

instance : Category (MD X) where
  Hom := Hom
  id _ := ⟨fun _ => .id, fun _ _ => rfl⟩
  comp f g := ⟨fun _ => (g.app _).comp (f.app _),
    fun a v => (g.nat a _).trans (congrArg (g.app _) (f.nat a v))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def pull (u : X.Map Y) (M : MD Y) : MD X where
  obj x := M.obj (u.app x)
  map a := M.map (u.arr a)
  comp a b v := by rw [u.comp, M.comp]

def Cart (M : MD X) := ∀ ⦃A B⦄ ⦃φ : A ⟶ B⦄ ⦃x y⦄ (a : X.arr φ x y), IsBC (M.map a)

def Vanish (M : MD X) := ∀ ⦃A⦄ (x : X.pt A) (v : M.obj x), v = 0

def Bij (f : M ⟶ N) := ∀ ⦃A⦄ (x : X.pt A), Function.Bijective (f.app x)

end MD

namespace CD

structure Hom (P Q : CD X) where
  app {A} (x : X.pt A) : (P.obj x).Hom (Q.obj x)
  nat {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) :
    (Q.map a).comp (app x) ≈ₕ (app y).comp (P.map a)

/-- Morphisms are actual chain maps, but compatibility is only up to homotopy. -/
instance : Category (CD X) where
  Hom := Hom
  id _ := ⟨fun _ => BComplex.id _, fun _ => Rel.refl _⟩
  comp f g := ⟨fun _ => (g.app _).comp (f.app _),
    fun a => ((g.nat a).pre (f.app _)).trans ((f.nat a).post (g.app _))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def pull (u : X.Map Y) (P : CD Y) : CD X where
  obj x := P.obj (u.app x)
  map a := P.map (u.arr a)
  comp a b := by rw [u.comp]; exact P.comp _ _

def Hom.pull {P Q : CD Y} (f : P ⟶ Q) (u : X.Map Y) : P.pull u ⟶ Q.pull u :=
  ⟨fun _ => f.app _, fun a => f.nat (u.arr a)⟩

def H (P : CD X) (n : ℤ) : MD X where
  obj x := (P.obj x).H n
  map a := (P.map a).H n
  comp a b v := (comp_H ..).symm.trans ((P.comp a b).H v)

def Hom.H (f : P ⟶ Q) (n : ℤ) : P.H n ⟶ Q.H n :=
  ⟨fun x => (f.app x).H n, fun a v =>
    (comp_H ..).symm.trans (((f.nat a).H v).trans (comp_H ..))⟩

def QI (f : P ⟶ Q) := ∀ ⦃A⦄ (x : X.pt A), (f.app x).QI
def Eqv (f : P ⟶ Q) := ∀ ⦃A⦄ (x : X.pt A), (f.app x).IsEqv
def Perf (P : CD X) := ∀ ⦃A⦄ (x : X.pt A), (P.obj x).IsPerf
def Cart (P : CD X) := ∀ ⦃A B⦄ ⦃φ : A ⟶ B⦄ ⦃x y⦄ (a : X.arr φ x y), (P.map a).IsCart

end CD

end Mesh
end OAI.NumberTheory.Langlands.AG
