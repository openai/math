module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Functors of points

For the algebraic geometry in the series we use spaces presented as functors
of points on all affine tests. In particular, a scheme is represented here by
its functor of points. This keeps e.g. products, group actions and pullback of
bundles easy to work with. We use `Type` for rings throughout.

This file defines the category `Space k` of functors from commutative
`k`-algebras to `Type`. We work over a fixed base ring `k` and leave implicit
that points are over that base. We include the basic example `Spec A` as
well as elementary lemmas.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

variable (k) in
/-- A functor from commutative `k`-algebras to `Type`. Writing `X A` for the
type of `A`-points of `X`, the structure maps are `X.map φ : X A → X B` for
`φ : A ⟶ B` (morphism in `CommAlgCat k`). No sheaf condition imposed here. -/
structure Space where
  /-- Points -/
  obj : CommAlgCat.{0} k → Type
  /-- Map on points -/
  map {A B} (φ : A ⟶ B) : obj A → obj B
  map_id {A} (x : obj A) : map (𝟙 _) x = x
  map_comp {A B C} (φ : A ⟶ B) (ψ : B ⟶ C) (x : obj A) :
    map (φ ≫ ψ) x = map ψ (map φ x)

namespace Space

attribute [simp] map_id map_comp

instance : CoeFun (Space k) (fun _ => CommAlgCat k → Type) := ⟨Space.obj⟩


/-- A morphism of spaces `f : X ⟶ Y`. The map on points is `f.app x`. -/
structure Hom (X Y : Space k) where
  /-- Map on points -/
  app {A} : X A → Y A
  naturality {A B} (φ : A ⟶ B) (x : X A) : app (X.map φ x) = Y.map φ (app x)

attribute [simp] Hom.naturality

instance : Category (Space k) where
  Hom := Hom
  id _ := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), by
    intro _ _ φ x
    rw [f.naturality, g.naturality]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y Z : Space k} {A B : CommAlgCat.{0} k}

@[simp] lemma id_app (x : X A) : (𝟙 X : X ⟶ X).app x = x := rfl
@[simp] lemma comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (x : X A) :
    (f ≫ g).app x = g.app (f.app x) := rfl

@[ext] lemma hom_ext {f g : X ⟶ Y}
    (h : ∀ (A) (x : X A), f.app x = g.app x) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  cases show @f = @g by funext A x; exact h A x
  rfl

@[simp] lemma inv_hom_app (e : X ≅ Y) (x : X A) : e.inv.app (e.hom.app x) = x :=
  congrArg (·.app x) e.hom_inv_id



@[simp] lemma hom_inv_app (e : X ≅ Y) (y : Y A) : e.hom.app (e.inv.app y) = y :=
  congrArg (·.app y) e.inv_hom_id

/-- Bijection on points induced by an isomorphism. -/
@[simps]
def equivOfIso (e : X ≅ Y) (A : CommAlgCat.{0} k) : X A ≃ Y A where
  toFun := e.hom.app
  invFun := e.inv.app
  left_inv := inv_hom_app _
  right_inv := hom_inv_app _

lemma isIso_iff_bijective (f : X ⟶ Y) :
    IsIso f ↔ ∀ A, Function.Bijective (@Hom.app _ _ _ _ f A) := by
  classical
  constructor
  · intro h A
    exact (equivOfIso (asIso f) A).bijective
  intro h
  let e A : X A ≃ Y A := Equiv.ofBijective f.app (h A)
  let g : Y ⟶ X :=
    ⟨fun {A} => (e A).symm, by
      intro A B φ y
      apply (e B).injective
      rw [Equiv.apply_symm_apply]
      change _ = f.app _
      rw [Hom.naturality]
      show _ = Y.map φ (e A ((e A).symm y))
      rw [Equiv.apply_symm_apply]⟩
  exact ⟨g, hom_ext fun A x => (e A).symm_apply_apply x,
    hom_ext fun A y => (e A).apply_symm_apply y⟩


end Space

variable {A B C : CommAlgCat.{0} k}

/-- The functor of points of the spectrum of a ring `A`. -/
def Spec (A : CommAlgCat.{0} k) : Space k where
  obj B := A ⟶ B
  map f x := x ≫ f
  map_id := Category.comp_id
  map_comp f g x := (Category.assoc x f g).symm

@[simp] lemma Spec_obj : (Spec A) B = (A ⟶ B) := rfl
@[simp] lemma Spec_map (φ : B ⟶ C) (x : A ⟶ B) : (Spec A).map φ x = x ≫ φ := rfl

/-- Morphism on spectra induced by a ring homomorphism. -/
def Spec.map (φ : A ⟶ B) : Spec B ⟶ Spec A where
  app x := φ ≫ x
  naturality ψ x := (Category.assoc φ x ψ).symm

@[simp] lemma Spec.map_app (φ : A ⟶ B) (x : B ⟶ C) : (Spec.map φ).app x = φ ≫ x := rfl
@[simp] lemma Spec.map_id : Spec.map (𝟙 A) = 𝟙 (Spec A) := rfl
@[simp] lemma Spec.map_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    Spec.map (φ ≫ ψ) = Spec.map ψ ≫ Spec.map φ := rfl

namespace Space

variable {X Y : Space k}

/-- Morphism corresponding to an `A`-point. -/
def ofPoint (x : X A) : Spec A ⟶ X where
  app ψ := X.map ψ x
  naturality φ ψ := X.map_comp ψ φ x

@[simp] lemma ofPoint_app (x : X A) (φ : A ⟶ B) : (ofPoint x).app φ = X.map φ x := rfl


@[simp] lemma ofPoint_id (x : X A) : (ofPoint x).app (𝟙 A) = x := X.map_id _

@[simp] lemma ofPoint_app_id (f : Spec A ⟶ X) : ofPoint (f.app (𝟙 A)) = f :=
  hom_ext fun _ x => by
    erw [ofPoint_app, ← f.naturality, Spec_map, Category.id_comp]

lemma ofPoint_comp (x : X A) (f : X ⟶ Y) :
    ofPoint x ≫ f = ofPoint (f.app x) :=
  hom_ext fun _ φ => f.naturality φ x

lemma ofPoint_map (φ : A ⟶ B) (x : X A) :
    ofPoint (X.map φ x) = Spec.map φ ≫ ofPoint x :=
  hom_ext fun _ ψ => (X.map_comp φ ψ x).symm

/-- Yoneda lemma. -/
@[simps]
def pointEquiv (X : Space k) (A : CommAlgCat.{0} k) : X A ≃ (Spec A ⟶ X) where
  toFun := ofPoint
  invFun f := f.app (𝟙 A)
  left_inv := ofPoint_id
  right_inv := ofPoint_app_id

lemma ext_spec {f g : Spec A ⟶ X} (h : f.app (𝟙 A) = g.app (𝟙 A)) : f = g :=
  (pointEquiv X A).symm.injective h

lemma mono_iff_injective (f : X ⟶ Y) :
    Mono f ↔ ∀ A, Function.Injective (@Hom.app _ _ _ _ f A) := by
  constructor
  · intro h A x y e
    apply (pointEquiv X A).injective
    apply (cancel_mono f).mp
    rw [pointEquiv_apply, ofPoint_comp, e, pointEquiv_apply, ofPoint_comp]
  · exact fun h => ⟨fun _ _ e => hom_ext fun A x => h A (congrArg (·.app x) e)⟩


end Space
end OAI.NumberTheory.Langlands.AG
