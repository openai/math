module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mat.Kronecker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatP

/-!
# Kronecker products on finite projectives
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Idempotents

namespace BSD.SharedCat.MatP

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (φ : R →+* T) (ψ : S →+* T) (h : ∀ x y, Commute (φ x) (ψ y))

/-- Kronecker product of two matrices over the source rings. -/
def kron₀ {X X' : Mat R} {Y Y' : Mat S} (f : X ⟶ X') (g : Y ⟶ Y') :
    Mat.of (R := T) (X × Y) ⟶ Mat.of (X' × Y') :=
  Mat.kron ((Mat.prolong φ).map f) ((Mat.prolong ψ).map g)

include h in
theorem kron₀_comp {X X' X'' : Mat R} {Y Y' Y'' : Mat S}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    kron₀ φ ψ (f ≫ f') (g ≫ g') = kron₀ φ ψ f g ≫ kron₀ φ ψ f' g' := by
  unfold kron₀
  rw [Functor.map_comp, Functor.map_comp]
  exact (Mat.kron_comp_kron _ _ _ _ (fun _ _ _ _ => h ..)).symm

/-- Kronecker product on objects. -/
@[instance_reducible]
def prod (X : MatP R) (Y : MatP S) : MatP T where
  X := Mat.of (X.X × Y.X)
  p := kron₀ φ ψ X.p Y.p
  idem := by rw [← kron₀_comp φ ψ h, X.idem, Y.idem]

variable {X X' X'' : MatP R} {Y Y' Y'' : MatP S}

/-- Kronecker product on morphisms. -/
def kron (f : X ⟶ X') (g : Y ⟶ Y') : prod φ ψ h X Y ⟶ prod φ ψ h X' Y' where
  f := kron₀ φ ψ f.f g.f
  comm := by
    unfold prod
    dsimp only
    rw [← kron₀_comp φ ψ h, ← kron₀_comp φ ψ h, f.comm, g.comm]

@[simp] theorem kron_mat_apply (f : X ⟶ X') (g : Y ⟶ Y') (i j) :
    (kron φ ψ h f g).f.mat i j = φ (f.f.mat i.1 j.1) * ψ (g.f.mat i.2 j.2) := rfl

@[simp] theorem kron_id :
    kron φ ψ h (𝟙 X) (𝟙 Y) = 𝟙 _ := rfl

theorem kron_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    kron φ ψ h (f ≫ f') (g ≫ g') = kron φ ψ h f g ≫ kron φ ψ h f' g' :=
  Karoubi.hom_ext _ _ (kron₀_comp φ ψ h ..)

@[simp] theorem kron_zero (f : X ⟶ X') :
    kron φ ψ h f (0 : Y ⟶ Y') = 0 := by ext; simp

@[simp] theorem zero_kron (g : Y ⟶ Y') :
    kron φ ψ h (0 : X ⟶ X') g = 0 := by ext; simp

@[simp] theorem kron_add (f : X ⟶ X') (g g' : Y ⟶ Y') :
    kron φ ψ h f (g + g') = kron φ ψ h f g + kron φ ψ h f g' := by ext; simp [mul_add]

@[simp] theorem add_kron (f f' : X ⟶ X') (g : Y ⟶ Y') :
    kron φ ψ h (f + f') g = kron φ ψ h f g + kron φ ψ h f' g := by ext; simp [add_mul]

/-- Uncurried Kronecker product. -/
@[instance_reducible]
def uncurry : MatP R × MatP S ⥤ MatP T where
  obj p := prod φ ψ h p.1 p.2
  map f := kron φ ψ h f.1 f.2
  map_id _ := rfl
  map_comp _ _ := kron_comp ..

/-- Tensor bifunctor. -/
@[instance_reducible]
def tensor : MatP R ⥤ MatP S ⥤ MatP T :=
  Functor.curry.obj (uncurry φ ψ h)

@[simp] theorem tensor_obj_obj :
    ((tensor φ ψ h).obj X).obj Y = prod φ ψ h X Y := rfl

@[simp] theorem tensor_obj_map (g : Y ⟶ Y') :
    ((tensor φ ψ h).obj X).map g = kron φ ψ h (𝟙 X) g := rfl

@[simp] theorem tensor_map_app (f : X ⟶ X') :
    ((tensor φ ψ h).map f).app Y = kron φ ψ h f (𝟙 Y) := rfl

instance (X : MatP R) : ((tensor φ ψ h).obj X).Additive where
  map_add := kron_add ..

instance (Y : MatP S) : ((tensor φ ψ h).flip.obj Y).Additive where
  map_add := add_kron ..

theorem tensor_kron (f : X ⟶ X') (g : Y ⟶ Y') :
    ((tensor φ ψ h).map f).app Y ≫ ((tensor φ ψ h).obj X').map g =
      kron φ ψ h f g := by
  erw [tensor_map_app, tensor_obj_map, ← kron_comp, Category.comp_id, Category.id_comp]

section Free

variable (A A' : Mat R) (B B' : Mat S)

theorem prod_free_p :
    (prod φ ψ h ((free R).obj A) ((free S).obj B)).p = 𝟙 _ := by
  change Mat.kron ((Mat.prolong φ).map (𝟙 A)) ((Mat.prolong ψ).map (𝟙 B)) = _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Mat.kron_id]
  rfl

/-- Comparison on free modules. -/
def prodFree : prod φ ψ h ((free R).obj A) ((free S).obj B) ≅
    (free T).obj (((Mat.tensor φ ψ h).obj A).obj B) where
  hom := ⟨𝟙 _, by erw [prod_free_p, Category.id_comp, Category.id_comp]; rfl⟩
  inv := ⟨𝟙 _, by erw [prod_free_p, Category.comp_id, Category.comp_id]; rfl⟩
  hom_inv_id := Karoubi.hom_ext _ _ (by
    change 𝟙 _ ≫ 𝟙 _ = (prod ..).p
    rw [prod_free_p, Category.id_comp])
  inv_hom_id := Karoubi.hom_ext _ _ (Category.id_comp (𝟙 _))

theorem prodFree_hom : (prodFree φ ψ h A B).hom.f = 𝟙 _ := rfl

theorem prodFree_inv : (prodFree φ ψ h A B).inv.f = 𝟙 _ := rfl

variable {A A' B B'}

theorem prodFree_natural (f : A ⟶ A') (g : B ⟶ B') :
    kron φ ψ h ((free R).map f) ((free S).map g) ≫ (prodFree φ ψ h _ _).hom =
      (prodFree φ ψ h _ _).hom ≫ (free T).map (kron₀ φ ψ f g) :=
  Karoubi.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

end Free

end BSD.SharedCat.MatP

end OAI.NumberTheory.BirchSwinnertonDyer
