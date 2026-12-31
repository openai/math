module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Quasi-coherent modules

We use the definition via points. Thus an object is a family of modules
indexed by points, compatible with extension of scalars. This convention
makes pullback strictly compatible with composition. Tensor likewise
works pointwise. Cokernels, but not kernels, work pointwise.

Maps within a QC module M are written as `M.map φ h v`, where `φ : A ⟶ B`,
`h : X.map φ x = y`, and `v : M.obj x`. (Here `x : X A`, `y : X B`.)
We use `y` and `h` instead of fixing the target module to be
`M.obj (X.map φ x)` so that there are no casts in the composition law.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

/-- Quasi-coherent modules on a space `X`. -/
structure QC (X : Space k) where
  /-- The module at a point -/
  obj {A} : X A → ModuleCat.{0} A
  /-- Functoriality in point -/
  map {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) : obj x → obj y
  map_add' {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (u v : obj x) :
    map φ h (u + v) = map φ h u + map φ h v
  map_smul' {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (a : A) (v : obj x) :
    map φ h (a • v) = φ a • map φ h v
  map_id {A} (x : X A) (v : obj x) : map (𝟙 _) (X.map_id _) v = v
  map_map {A B C} {x : X A} {y : X B} {z : X C} (φ : A ⟶ B) (ψ : B ⟶ C)
      (h : X.map φ x = y) (h' : X.map ψ y = z) (v : obj x) :
    map ψ h' (map φ h v) = map (φ ≫ ψ) (by rw [X.map_comp, h, h']) v

  /-- Maps identify the target with extension of scalars of the source. -/
  isBC' {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    IsBC (⟨⟨map φ h, map_add' φ h⟩, map_smul' φ h⟩ :
      obj x →ₛₗ[(φ.hom : A →+* B)] obj y)

namespace QC

attribute [simp] map_add' map_smul' map_id map_map

variable {X Y Z : Space k}

/-- A morphism of quasi-coherent modules `f : M ⟶ N`, evaluated on points
as `f.app x v`. -/
structure Hom (M N : QC X) where
  /-- The linear map at the given point -/
  app {A} (x : X A) : M.obj x → N.obj x
  app_add {A} (x : X A) (u v : M.obj x) : app x (u + v) = app x u + app x v
  app_smul {A} (x : X A) (a : A) (v : M.obj x) : app x (a • v) = a • app x v
  naturality {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (v : M.obj x) :
    app y (M.map φ h v) = N.map φ h (app x v)

attribute [simp] Hom.app_add Hom.app_smul Hom.naturality

instance : Category (QC X) where
  Hom := Hom
  id _ := {
    app _ v := v
    app_add _ _ _ := rfl
    app_smul _ _ _ := rfl
    naturality _ _ _ := rfl
  }
  comp f g := {
    app x v := g.app x (f.app x v)
    app_add _ _ _ := by simp
    app_smul _ _ _ := by simp
    naturality _ _ _ := by simp
  }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {M N P : QC X} {A : CommAlgCat.{0} k}

@[simp] lemma id_app (x : X A) (v : M.obj x) : (𝟙 M : M ⟶ M).app x v = v := rfl
@[simp] lemma comp_app (f : M ⟶ N) (g : N ⟶ P) (x : X A) (v : M.obj x) :
    (f ≫ g).app x v = g.app x (f.app x v) := rfl

@[ext] lemma hom_ext {f g : M ⟶ N}
    (h : ∀ A (x : X A) (v : M.obj x), f.app x v = g.app x v) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  cases show @f = @g by funext A x v; exact h A x v
  rfl

variable {B : CommAlgCat.{0} k} {x : X A} {y : X B}

/-- Structure map as a semilinear map -/
def mapL (M : QC X) (φ : A ⟶ B) (h : X.map φ x = y) :
    M.obj x →ₛₗ[(φ.hom : A →+* B)] M.obj y :=
  ⟨⟨M.map φ h, M.map_add' _ _⟩, M.map_smul' _ _⟩

@[simp↓] lemma mapL_apply (φ : A ⟶ B) (h : X.map φ x = y) (v : M.obj x) :
    M.mapL φ h v = M.map φ h v := rfl

lemma isBC (M : QC X) (φ : A ⟶ B) (h : X.map φ x = y) :
    IsBC (M.mapL φ h) := M.isBC' φ h

/-- Component at a point as a linear map -/
def Hom.appL (f : M ⟶ N) (x : X A) : M.obj x →ₗ[A] N.obj x :=
  ⟨⟨f.app x, f.app_add _⟩, f.app_smul _⟩

@[simp↓] lemma Hom.appL_apply (f : M ⟶ N) (x : X A) (v : M.obj x) :
    f.appL x v = f.app x v := rfl

@[simp] lemma map_zero' (M : QC X) (φ : A ⟶ B) (h : X.map φ x = y) :
    M.map φ h 0 = 0 := _root_.map_zero (M.mapL φ h)

@[simp] lemma map_neg' (φ : A ⟶ B) (h : X.map φ x = y) (v : M.obj x) :
    M.map φ h (-v) = -M.map φ h v := _root_.map_neg (M.mapL φ h) v

@[simp] lemma map_sub' (φ : A ⟶ B) (h : X.map φ x = y) (u v : M.obj x) :
    M.map φ h (u - v) = M.map φ h u - M.map φ h v := _root_.map_sub (M.mapL φ h) u v

@[simp] lemma Hom.app_zero (f : M ⟶ N) (x : X A) :
    f.app x 0 = 0 := _root_.map_zero (f.appL x)

@[simp] lemma Hom.app_neg (f : M ⟶ N) (x : X A) (v : M.obj x) :
    f.app x (-v) = -f.app x v := _root_.map_neg (f.appL x) v

@[simp] lemma Hom.app_sub (f : M ⟶ N) (x : X A) (u v : M.obj x) :
    f.app x (u - v) = f.app x u - f.app x v := _root_.map_sub (f.appL x) u v

@[simp] lemma inv_hom_app (e : M ≅ N) (x : X A) (v : M.obj x) :
    e.inv.app x (e.hom.app x v) = v :=
  congrArg (·.app x v) e.hom_inv_id

@[simp] lemma hom_inv_app (e : M ≅ N) (x : X A) (v : N.obj x) :
    e.hom.app x (e.inv.app x v) = v :=
  congrArg (·.app x v) e.inv_hom_id

/-- Evaluation at a point -/
def ev (x : X A) : QC X ⥤ ModuleCat.{0} A where
  obj M := M.obj x
  map f := ModuleCat.ofHom (f.appL x)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma ev_obj (x : X A) : (ev x).obj M = M.obj x := rfl

@[simp] lemma ev_map_hom (x : X A) (f : M ⟶ N) :
    ((ev x).map f).hom = f.appL x := rfl

@[simp] lemma ev_map_apply (x : X A) (f : M ⟶ N) (v : M.obj x) :
    (ev x).map f v = f.app x v := rfl

/-- Strict pullback -/
@[simps obj_obj obj_map map_app]
def pull (a : X ⟶ Y) : QC Y ⥤ QC X where
  obj M := {
    obj x := M.obj (a.app x)
    map φ h := M.map φ (by rw [← a.naturality, h])
    map_add' _ _ _ _ := M.map_add' _ _ _ _
    map_smul' _ _ _ _ := M.map_smul' _ _ _ _
    map_id _ _ := M.map_id _ _
    map_map _ _ _ _ _ := M.map_map _ _ _ _ _
    isBC' _ _ := M.isBC' _ _
  }
  map f := {
    app x := f.app (a.app x)
    app_add _ _ _ := f.app_add _ _ _
    app_smul _ _ _ := f.app_smul _ _ _
    naturality _ _ _ := f.naturality _ _ _
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma pull_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    pull (a ≫ b) = pull b ⋙ pull a := rfl

lemma pull_id : pull (𝟙 X) = 𝟭 _ := rfl

lemma pull_ev (a : X ⟶ Y) (x : X A) :
    pull a ⋙ ev x = ev (a.app x) := rfl

/-- Constructor for a morphism with bundled linear maps -/
@[simps app]
def Hom.mk' (app : ∀ {A} (x : X A), M.obj x →ₗ[A] N.obj x)
    (naturality : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
      (v : M.obj x), app y (M.map φ h v) = N.map φ h (app x v)) : M ⟶ N where
  app x := app x
  app_add x := (app x).map_add
  app_smul x := (app x).map_smul
  naturality := naturality

/-- Constructor with bundled semilinear maps -/
@[simps obj map]
def mk' (obj : ∀ {A}, X A → ModuleCat.{0} A)
    (map : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (_h : X.map φ x = y),
      obj x →ₛₗ[(φ.hom : A →+* B)] obj y)
    (map_id : ∀ {A} (x : X A) (v : obj x), map (𝟙 _) (X.map_id _) v = v)
    (map_map : ∀ {A B C} {x : X A} {y : X B} {z : X C} (φ : A ⟶ B) (ψ : B ⟶ C)
      (h : X.map φ x = y) (h' : X.map ψ y = z) (v : obj x),
      map ψ h' (map φ h v) = map (φ ≫ ψ) (by rw [X.map_comp, h, h']) v)
    (isBC : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y),
      IsBC (map φ h)) : QC X where
  obj := obj
  map φ h := map φ h
  map_add' φ h := (map φ h).map_add
  map_smul' φ h := (map φ h).map_smulₛₗ
  map_id := map_id
  map_map := map_map
  isBC' := isBC

end QC
end OAI.NumberTheory.Langlands.AG
