module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Scene

/-!
# Moving across a pair of isomorphisms

Notation for use in stabilization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X X' Y Y' Z Z' : Obj}

/-- Present in different coordinates. -/
def migrate (x : X ≅ X') (y : Y ≅ Y') : (X ⟶ Y) →+ (X' ⟶ Y') :=
  AddMonoidHom.mk' (fun f => x.inv ≫ f ≫ y.hom)
    (by intros; rw [Preadditive.add_comp,Preadditive.comp_add])

lemma migrate_def (x : X ≅ X') (y : Y ≅ Y') (f) :
    migrate x y f = x.inv ≫ f ≫ y.hom := rfl

@[reassoc]
lemma hom_migrate (x : X ≅ X') (y : Y ≅ Y') (f) :
    x.hom ≫ migrate x y f = f ≫ y.hom := by simp [migrate_def]

lemma migrate_eq (x : X ≅ X') (y : Y ≅ Y') (f) (g) :
    migrate x y f = g ↔ x.hom ≫ g = f ≫ y.hom := by
  rw [← hom_migrate,cancel_epi]
  exact eq_comm

@[simp] lemma migrate_symm (x : X ≅ X') (y : Y ≅ Y') (f) :
    migrate x.symm y.symm (migrate x y f) = f := by simp [migrate_def]

lemma migrate_inj (x : X ≅ X') (y : Y ≅ Y') :
    Injective (migrate x y) :=
  LeftInverse.injective (migrate_symm x y)


@[simp] lemma migrate_id (x : X ≅ X') : migrate x x (𝟙 X) = 𝟙 X' := by simp [migrate_def]

lemma migrate_comp (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') (f) (g) :
    migrate x y f ≫ migrate y z g = migrate x z (f ≫ g) := by simp [migrate_def]

lemma migrate_trans {A B : Obj} (x : X ≅ X') (y : Y ≅ Y') (a : X' ≅ A) (b : Y' ≅ B) (f) :
    migrate a b (migrate x y f) = migrate (x ≪≫ a) (y ≪≫ b) f := by simp [migrate_def]

lemma left_migrate (x : X ≅ X') (y : Y ≅ Y') (f) (A : Obj) :
    A ◁ migrate x y f = migrate (whiskerLeftIso A x) (whiskerLeftIso A y) (A ◁ f) := by
  rw [migrate_def,migrate_def,whiskerLeft_comp,whiskerLeft_comp]; rfl

lemma right_migrate (x : X ≅ X') (y : Y ≅ Y') (f) (A : Obj) :
    migrate x y f ▷ A = migrate (whiskerRightIso x A) (whiskerRightIso y A) (f ▷ A) := by
  rw [migrate_def,migrate_def,comp_whiskerRight,comp_whiskerRight]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
