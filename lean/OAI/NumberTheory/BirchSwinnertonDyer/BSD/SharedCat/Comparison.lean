module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pi
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparison maps for finite tensor products

Functorial maps `tensorPi.μ` and `tensorPi.δ` for lax and oplax monoidal
functors; for strong monoidal functors they form `tensorPi.μIso`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C ⥤ D) (G : D ⥤ E)
  {ι : Type*}

namespace tensorList

section Lax
variable [F.LaxMonoidal]

/-- Comparison map of a lax monoidal functor. -/
protected def μ (X : ι → C) : (s : List ι) →
    (tensorList (fun i => F.obj (X i)) s ⟶ F.obj (tensorList X s))
  | [] => LaxMonoidal.ε F
  | i :: s => F.obj (X i) ◁ tensorList.μ X s ≫ LaxMonoidal.μ F _ _

theorem μ_id (X : ι → C) (s : List ι) : tensorList.μ (𝟭 C) X s = 𝟙 _ := by
  induction s with
  | nil => rfl
  | cons => simp [tensorList.μ, tensorList, *]

set_option backward.defeqAttrib.useBackward true in
theorem μ_comp [G.LaxMonoidal] (X : ι → C) (s : List ι) :
    tensorList.μ (F ⋙ G) X s =
      tensorList.μ G (fun i => F.obj (X i)) s ≫ G.map (tensorList.μ F X s) := by
  induction s with
  | nil => rfl
  | cons => simp [tensorList.μ, tensorList, *]

theorem μ_natural {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) (s : List ι) :
    map (fun i => F.map (f i)) s ≫ tensorList.μ F Y s =
      tensorList.μ F X s ≫ F.map (map f s) := by
  induction s with
  | nil => simp [map, tensorList.μ, tensorList]
  | cons i s ih =>
    simp only [map, tensorList, tensorList.μ, Category.assoc]
    rw [tensorHom_comp_whiskerLeft_assoc, ih, ← whiskerLeft_comp_tensorHom_assoc,
      LaxMonoidal.μ_natural]

theorem μ_app {F F' : C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal]
    (τ : F ⟶ F') [NatTrans.IsMonoidal τ] (X : ι → C) (s : List ι) :
    tensorList.μ F X s ≫ τ.app (tensorList X s) =
      map (fun i => τ.app (X i)) s ≫ tensorList.μ F' X s := by
  induction s with
  | nil => simp [map, tensorList.μ, tensorList]
  | cons i s ih =>
    simp [map, tensorList.μ, tensorList]
    rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, ih]
end Lax

section Oplax
variable [F.OplaxMonoidal]

/-- Comparison map of an oplax monoidal functor. -/
protected def δ (X : ι → C) : (s : List ι) →
    (F.obj (tensorList X s) ⟶ tensorList (fun i => F.obj (X i)) s)
  | [] => OplaxMonoidal.η F
  | i :: s => OplaxMonoidal.δ F _ _ ≫ F.obj (X i) ◁ tensorList.δ X s

theorem δ_id (X : ι → C) (s : List ι) : tensorList.δ (𝟭 C) X s = 𝟙 _ := by
  induction s with
  | nil => rfl
  | cons => simp [tensorList.δ, tensorList, *]

set_option backward.defeqAttrib.useBackward true in
theorem δ_comp [G.OplaxMonoidal] (X : ι → C) (s : List ι) :
    tensorList.δ (F ⋙ G) X s =
      G.map (tensorList.δ F X s) ≫ tensorList.δ G (fun i => F.obj (X i)) s := by
  induction s with
  | nil => rfl
  | cons => simp [tensorList.δ, tensorList, *]

theorem δ_natural {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) (s : List ι) :
    tensorList.δ F X s ≫ map (fun i => F.map (f i)) s =
      F.map (map f s) ≫ tensorList.δ F Y s := by
  induction s with
  | nil => simp [map, tensorList.δ, tensorList]
  | cons i s ih =>
    simp only [map, tensorList, tensorList.δ, Category.assoc]
    rw [whiskerLeft_comp_tensorHom, ih, ← tensorHom_comp_whiskerLeft,
      OplaxMonoidal.δ_natural_assoc]

end Oplax

variable [F.Monoidal]

theorem μ_δ (X : ι → C) (s : List ι) :
    tensorList.μ F X s ≫ tensorList.δ F X s = 𝟙 _ := by
  induction s with
  | nil => exact Monoidal.ε_η F
  | cons i s ih =>
    simp only [tensorList.μ, tensorList.δ, tensorList, Category.assoc]
    rw [Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalCategory.whiskerLeft_id]

theorem δ_μ (X : ι → C) (s : List ι) :
    tensorList.δ F X s ≫ tensorList.μ F X s = 𝟙 _ := by
  induction s with
  | nil => exact Monoidal.η_ε F
  | cons i s ih =>
    simp only [tensorList.μ, tensorList.δ, tensorList, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Monoidal.δ_μ]

end tensorList

namespace tensorPi

variable [Finite ι]
section Lax
variable [F.LaxMonoidal]

/-- Comparison map of a lax monoidal functor. -/
protected def μ (X : ι → C) :
    tensorPi (fun i => F.obj (X i)) ⟶ F.obj (tensorPi X) :=
  tensorList.μ F X (indices ι)

@[simp]
theorem μ_id (X : ι → C) : tensorPi.μ (𝟭 C) X = 𝟙 _ :=
  tensorList.μ_id ..

@[simp]
theorem μ_comp [G.LaxMonoidal] (X : ι → C) :
    tensorPi.μ (F ⋙ G) X =
      tensorPi.μ G (fun i => F.obj (X i)) ≫ G.map (tensorPi.μ F X) :=
  tensorList.μ_comp ..

@[reassoc]
theorem μ_natural {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) :
    tensorPi.map (fun i => F.map (f i)) ≫ tensorPi.μ F Y =
      tensorPi.μ F X ≫ F.map (tensorPi.map f) :=
  tensorList.μ_natural ..

@[reassoc]
theorem μ_app {F F' : C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal]
    (τ : F ⟶ F') [NatTrans.IsMonoidal τ] (X : ι → C) :
    tensorPi.μ F X ≫ τ.app (tensorPi X) =
      tensorPi.map (fun i => τ.app (X i)) ≫ tensorPi.μ F' X :=
  tensorList.μ_app ..

end Lax
section Oplax
variable [F.OplaxMonoidal]

/-- Comparison map of an oplax monoidal functor. -/
protected def δ (X : ι → C) :
    F.obj (tensorPi X) ⟶ tensorPi (fun i => F.obj (X i)) :=
  tensorList.δ F X (indices ι)

@[simp]
theorem δ_id (X : ι → C) : tensorPi.δ (𝟭 C) X = 𝟙 _ :=
  tensorList.δ_id ..

@[simp]
theorem δ_comp [G.OplaxMonoidal] (X : ι → C) :
    tensorPi.δ (F ⋙ G) X =
      G.map (tensorPi.δ F X) ≫ tensorPi.δ G (fun i => F.obj (X i)) :=
  tensorList.δ_comp ..

@[reassoc]
theorem δ_natural {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) :
    tensorPi.δ F X ≫ tensorPi.map (fun i => F.map (f i)) =
      F.map (tensorPi.map f) ≫ tensorPi.δ F Y :=
  tensorList.δ_natural ..

end Oplax

variable [F.Monoidal]

@[reassoc (attr := simp)]
theorem μ_δ (X : ι → C) : tensorPi.μ F X ≫ tensorPi.δ F X = 𝟙 _ :=
  tensorList.μ_δ ..

@[reassoc (attr := simp)]
theorem δ_μ (X : ι → C) : tensorPi.δ F X ≫ tensorPi.μ F X = 𝟙 _ :=
  tensorList.δ_μ ..

/-- Comparison isomorphism. -/
@[simps]
protected def μIso (X : ι → C) :
    tensorPi (fun i => F.obj (X i)) ≅ F.obj (tensorPi X) where
  hom := tensorPi.μ F X
  inv := tensorPi.δ F X

instance (X : ι → C) : IsIso (tensorPi.μ F X) := (tensorPi.μIso F X).isIso_hom
instance (X : ι → C) : IsIso (tensorPi.δ F X) := (tensorPi.μIso F X).isIso_inv

@[simp]
theorem inv_μ (X : ι → C) : inv (tensorPi.μ F X) = tensorPi.δ F X := by
  rw [← cancel_epi (tensorPi.μ F X), IsIso.hom_inv_id, μ_δ]

@[simp]
theorem inv_δ (X : ι → C) : inv (tensorPi.δ F X) = tensorPi.μ F X := by
  rw [← cancel_epi (tensorPi.δ F X), IsIso.hom_inv_id, δ_μ]

end tensorPi
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
