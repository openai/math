module
public import Mathlib.CategoryTheory.NatIso

/-!
# Chosen binary products

A minimal API, so we can make strict choices in certain geometric categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

class ProdCat (C : Type u) [Category.{v} C] where
  prod : C → C → C
  fst (X Y) : prod X Y ⟶ X
  snd (X Y) : prod X Y ⟶ Y
  fork {X Y A} : (A ⟶ X) → (A ⟶ Y) → (A ⟶ prod X Y)
  fork_fst {X Y A} (f : A ⟶ X) (g : A ⟶ Y) : fork f g ≫ fst X Y = f
  fork_snd {X Y A} (f : A ⟶ X) (g : A ⟶ Y) : fork f g ≫ snd X Y = g
  ext {X Y A} {f g : A ⟶ prod X Y}
    (h : f ≫ fst X Y = g ≫ fst X Y)
    (h' : f ≫ snd X Y = g ≫ snd X Y) : f = g

scoped infixr:70 " ×ᶜ " => ProdCat.prod

namespace ProdCat

attribute [reassoc (attr := simp)] fork_fst fork_snd

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
  [ProdCat C] [ProdCat C'] [ProdCat C'']
  {A B X X' X'' Y Y' Y'' Z Z' : C}

@[simp] lemma fork_id (X Y : C) :
    fork (fst X Y) (snd X Y) = 𝟙 (X ×ᶜ Y) :=
  ext (by simp) (by simp)

@[simp] lemma fork_proj (f : A ⟶ X ×ᶜ Y) :
    fork (f ≫ fst X Y) (f ≫ snd X Y) = f :=
  ext (by simp) (by simp)

lemma comp_fork (k : A ⟶ B) (f : B ⟶ X) (g : B ⟶ Y) :
    k ≫ fork f g = fork (k ≫ f) (k ≫ g) :=
  ext (by simp) (by simp)

/-- Product map. -/
@[instance_reducible] def pm (f : X ⟶ X') (g : Y ⟶ Y') :
    X ×ᶜ Y ⟶ X' ×ᶜ Y' :=
  fork (fst X Y ≫ f) (snd X Y ≫ g)

@[reassoc (attr := simp)] lemma pm_fst (f : X ⟶ X') (g : Y ⟶ Y') :
    pm f g ≫ fst X' Y' = fst X Y ≫ f := fork_fst ..

@[reassoc (attr := simp)] lemma pm_snd (f : X ⟶ X') (g : Y ⟶ Y') :
    pm f g ≫ snd X' Y' = snd X Y ≫ g := fork_snd ..

@[simp] lemma pm_id (X Y : C) : pm (𝟙 X) (𝟙 Y) = 𝟙 (X ×ᶜ Y) :=
  ext (by simp) (by simp)

@[reassoc (attr := simp)] lemma pm_comp_pm (f : X ⟶ X') (g : Y ⟶ Y')
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    pm f g ≫ pm f' g' = pm (f ≫ f') (g ≫ g') :=
  ext (by simp) (by simp)

@[reassoc (attr := simp)] lemma fork_pm (f : A ⟶ X) (g : A ⟶ Y)
    (f' : X ⟶ X') (g' : Y ⟶ Y') :
    fork f g ≫ pm f' g' = fork (f ≫ f') (g ≫ g') :=
  ext (by simp) (by simp)

@[instance_reducible] def pmIso (e : X ≅ X') (e' : Y ≅ Y') :
    X ×ᶜ Y ≅ X' ×ᶜ Y' where
  hom := pm e.hom e'.hom
  inv := pm e.inv e'.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

instance pm_isIso (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (pm f g) :=
  (inferInstance : IsIso (pmIso (asIso f) (asIso g)).hom)

/-- Product with a fixed factor on the left. -/
@[instance_reducible] def left (X : C) : C ⥤ C where
  obj Y := X ×ᶜ Y
  map g := pm (𝟙 X) g
  map_id _ := pm_id ..
  map_comp _ _ := by simp

@[instance_reducible] def right (Y : C) : C ⥤ C where
  obj X := X ×ᶜ Y
  map f := pm f (𝟙 Y)
  map_id _ := pm_id ..
  map_comp _ _ := by simp

@[instance_reducible] def diag (X : C) : X ⟶ X ×ᶜ X := fork (𝟙 X) (𝟙 X)

@[reassoc (attr := simp)] lemma diag_fst (X : C) : diag X ≫ fst X X = 𝟙 X := fork_fst ..
@[reassoc (attr := simp)] lemma diag_snd (X : C) : diag X ≫ snd X X = 𝟙 X := fork_snd ..

@[instance_reducible] def swap (X Y : C) : X ×ᶜ Y ⟶ Y ×ᶜ X :=
  fork (snd X Y) (fst X Y)

@[reassoc (attr := simp)] lemma swap_fst (X Y : C) :
    swap X Y ≫ fst Y X = snd X Y := fork_fst ..

@[reassoc (attr := simp)] lemma swap_snd (X Y : C) :
    swap X Y ≫ snd Y X = fst X Y := fork_snd ..

@[reassoc (attr := simp)] lemma swap_swap (X Y : C) :
    swap X Y ≫ swap Y X = 𝟙 _ := ext (by simp) (by simp)

instance (X Y : C) : IsIso (swap X Y) :=
  ⟨swap Y X, swap_swap .., swap_swap ..⟩

@[reassoc] lemma pm_swap (f : X ⟶ X') (g : Y ⟶ Y') :
    pm f g ≫ swap X' Y' = swap X Y ≫ pm g f :=
  ext (by simp) (by simp)

@[instance_reducible] def associator (X Y Z : C) :
    (X ×ᶜ Y) ×ᶜ Z ≅ X ×ᶜ Y ×ᶜ Z where
  hom := fork (fst _ _ ≫ fst _ _) (fork (fst _ _ ≫ snd _ _) (snd _ _))
  inv := fork (fork (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  hom_inv_id := by apply ext; apply ext <;> simp; simp
  inv_hom_id := by apply ext; simp; apply ext <;> simp

@[reassoc (attr := simp)] lemma associator_hom_fst (X Y Z : C) :
    (associator X Y Z).hom ≫ fst _ _ = fst _ _ ≫ fst _ _ := by
  simp [associator]

@[reassoc (attr := simp)] lemma associator_hom_snd_fst (X Y Z : C) :
    (associator X Y Z).hom ≫ snd _ _ ≫ fst _ _ = fst _ _ ≫ snd _ _ := by
  simp [associator]

@[reassoc (attr := simp)] lemma associator_hom_snd_snd (X Y Z : C) :
    (associator X Y Z).hom ≫ snd _ _ ≫ snd _ _ = snd _ _ := by
  simp [associator]

@[reassoc (attr := simp)] lemma associator_inv_fst_fst (X Y Z : C) :
    (associator X Y Z).inv ≫ fst _ _ ≫ fst _ _ = fst _ _ := by
  simp [associator]

@[reassoc (attr := simp)] lemma associator_inv_fst_snd (X Y Z : C) :
    (associator X Y Z).inv ≫ fst _ _ ≫ snd _ _ = snd _ _ ≫ fst _ _ := by
  simp [associator]

@[reassoc (attr := simp)] lemma associator_inv_snd (X Y Z : C) :
    (associator X Y Z).inv ≫ snd _ _ = snd _ _ ≫ snd _ _ := by
  simp [associator]

@[reassoc] lemma pm_associator (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    pm (pm f g) h ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ pm f (pm g h) :=
  ext (by simp) (ext (by simp) (by simp))

/-- Canonical comparison of products. -/
@[instance_reducible] def cmp (F : C ⥤ C') (X Y : C) :
    F.obj (X ×ᶜ Y) ⟶ F.obj X ×ᶜ F.obj Y :=
  fork (F.map (fst X Y)) (F.map (snd X Y))

@[reassoc (attr := simp)] lemma cmp_fst (F : C ⥤ C') (X Y : C) :
    cmp F X Y ≫ fst _ _ = F.map (fst X Y) :=
  fork_fst ..

@[reassoc (attr := simp)] lemma cmp_snd (F : C ⥤ C') (X Y : C) :
    cmp F X Y ≫ snd _ _ = F.map (snd X Y) :=
  fork_snd ..

@[reassoc] lemma cmp_fork (F : C ⥤ C') (f : A ⟶ X) (g : A ⟶ Y) :
    F.map (fork f g) ≫ cmp F X Y = fork (F.map f) (F.map g) := by
  apply ext <;> simp [← F.map_comp]

@[reassoc] lemma cmp_natural (F : C ⥤ C') (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (pm f g) ≫ cmp F X' Y' = cmp F X Y ≫ pm (F.map f) (F.map g) := by
  apply ext <;> simp [-Functor.map_comp, ← F.map_comp]

@[reassoc] lemma cmp_nat {F G : C ⥤ C'} (η : F ⟶ G) (X Y : C) :
    η.app (X ×ᶜ Y) ≫ cmp G X Y = cmp F X Y ≫ pm (η.app X) (η.app Y) :=
  ext (by simp) (by simp)

lemma cmp_identity (X Y : C) : cmp (𝟭 C) X Y = 𝟙 (X ×ᶜ Y) :=
  fork_id _ _

lemma cmp_comp (F : C ⥤ C') (G : C' ⥤ C'') (X Y : C) :
    cmp (F ⋙ G) X Y = G.map (cmp F X Y) ≫ cmp G (F.obj X) (F.obj Y) :=
  (cmp_fork G (F.map (fst X Y)) (F.map (snd X Y))).symm

/-- The functor preserves binary products. -/
def Preserves (F : C ⥤ C') : Prop :=
  ∀ X Y, IsIso (cmp F X Y)

lemma Preserves.identity : Preserves (𝟭 C) := by
  intro X Y
  rw [cmp_identity]
  exact (inferInstance : IsIso (𝟙 (X ×ᶜ Y)))

lemma Preserves.comp {F : C ⥤ C'} {G : C' ⥤ C''}
    (h : Preserves F) (k : Preserves G) : Preserves (F ⋙ G) := by
  intro X Y
  rw [cmp_comp]
  have := h X Y
  have := k (F.obj X) (F.obj Y)
  exact (inferInstance : IsIso (G.map (cmp F X Y) ≫ cmp G (F.obj X) (F.obj Y)))

end ProdCat
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
