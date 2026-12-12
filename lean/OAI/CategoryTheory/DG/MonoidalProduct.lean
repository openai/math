import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
Products of symmetric monoidal categories carry the componentwise tensor product.
-/

/-! Symmetric products and tensor functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

set_option backward.isDefEq.respectTransparency false

variable (C : Type*) (D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D]

scoped instance : SymmetricCategory (C × D) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f := Prod.hom_ext
    (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f Z := Prod.hom_ext
    (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z := Prod.hom_ext
    (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := Prod.hom_ext
    (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)
  symmetry X Y := Prod.hom_ext (symmetry X.1 Y.1) (symmetry X.2 Y.2)

lemma braid_tensorμ (A B X Y : C) :
    tensorμ A B X Y ≫ ((β_ A X).hom ⊗ₘ (β_ B Y).hom) =
      (β_ (A ⊗ B) (X ⊗ Y)).hom ≫ tensorμ X Y A B := by
  simp [tensorμ, braiding_swap_eq_inv_braiding Y A, tensorHom_def]

scoped instance : (tensor C).Braided where
  braided X Y := braid_tensorμ C X.1 X.2 Y.1 Y.2

scoped instance : (CategoryTheory.Prod.fst C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    associativity := by intros; simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
                                         Category.id_comp, Category.comp_id]; rfl
    left_unitality := by intros; simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]; rfl
    right_unitality := by intros; simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]; rfl
  }

scoped instance : (CategoryTheory.Prod.fst C D).Braided where
  braided X Y := (Category.id_comp (β_ X.1 Y.1).hom).trans (Category.comp_id _).symm

scoped instance : (CategoryTheory.Prod.snd C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    associativity := by intros; simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
                                         Category.id_comp, Category.comp_id]; rfl
    left_unitality := by intros; simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]; rfl
    right_unitality := by intros; simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]; rfl
  }

scoped instance : (CategoryTheory.Prod.snd C D).Braided where
  braided X Y := (Category.id_comp (β_ X.2 Y.2).hom).trans (Category.comp_id _).symm

variable (E : Type*) (H : Type*) [Category* E] [Category* H]
    [MonoidalCategory E] [MonoidalCategory H] [SymmetricCategory E] [SymmetricCategory H]

scoped instance : (Functor.diag C).Braided where
  braided X Y :=
    (Category.id_comp (Functor.diag C |>.map (β_ X Y).hom)).trans (Category.comp_id _).symm

scoped instance (F : C ⥤ D) (G : E ⥤ H) [F.Braided] [G.Braided] : (F.prod G).Braided where
  braided X Y := Prod.hom_ext (Functor.LaxBraided.braided (F := F) X.1 Y.1)
    (Functor.LaxBraided.braided (F := G) X.2 Y.2)

scoped instance (F : C ⥤ D) (G : C ⥤ E) [F.Braided] [G.Braided] : (F.prod' G).Braided :=
  inferInstanceAs ((Functor.diag C ⋙ F.prod G).Braided)

end

end OAI.CategoryTheory.DG
