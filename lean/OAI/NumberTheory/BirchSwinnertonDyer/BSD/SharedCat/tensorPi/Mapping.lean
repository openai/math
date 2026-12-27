module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token.TokenMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reindex

/-!
# Comparison maps: compatibilities with reindexing etc.

All statements here are for lax symmetric monoidal functors.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.tensorPi

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D]
  (F : C ⥤ D) [F.LaxBraided]
  {ι κ : Type*} [Finite ι] [Finite κ]

@[reassoc]
theorem μ_reindex_inv (e : ι ≃ κ) (X : κ → C) :
    tensorPi.μ F X ≫ F.map (reindex e X).inv =
      (reindex e (fun i => F.obj (X i))).inv ≫ tensorPi.μ F _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_reindex (e : ι ≃ κ) (X : κ → C) :
    tensorPi.μ F (fun i => X (e i)) ≫ F.map (reindex e X).hom =
      (reindex e (fun i => F.obj (X i))).hom ≫ tensorPi.μ F X := by
  rw [← Iso.inv_comp_eq, ← μ_reindex_inv_assoc, ← F.map_comp,
    Iso.inv_hom_id, F.map_id, Category.comp_id]

@[reassoc]
theorem μ_sigma {J : ι → Type*} [∀ i, Finite (J i)] (X : (Σ i, J i) → C) :
    tensorPi.μ F X ≫ F.map (sigma X).hom =
      (sigma (fun k => F.obj (X k))).hom ≫
      tensorPi.map (fun i => tensorPi.μ F (fun j => X ⟨i, j⟩)) ≫
      tensorPi.μ F _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_prod (X : ι × κ → C) :
    tensorPi.μ F X ≫ F.map (prod X).hom =
      (prod (fun k => F.obj (X k))).hom ≫
      tensorPi.map (fun i => tensorPi.μ F (fun j => X (i, j))) ≫
      tensorPi.μ F _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_sum (X : ι ⊕ κ → C) :
    tensorPi.μ F X ≫ F.map (sum X).hom =
      (sum (fun k => F.obj (X k))).hom ≫
      (tensorPi.μ F (fun i => X (.inl i)) ⊗ₘ tensorPi.μ F (fun j => X (.inr j))) ≫
      LaxMonoidal.μ F _ _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_split (p : ι → Prop) (X : ι → C) :
    tensorPi.μ F X ≫ F.map (split p X).hom =
      (split p (fun i => F.obj (X i))).hom ≫
      (tensorPi.μ F (fun i : {i // p i} => X i.1) ⊗ₘ
        tensorPi.μ F (fun i : {i // ¬ p i} => X i.1)) ≫
      LaxMonoidal.μ F _ _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_extract (i : ι) (X : ι → C) :
    tensorPi.μ F X ≫ F.map (extract i X).hom =
      (extract i (fun j => F.obj (X j))).hom ≫
      F.obj (X i) ◁ tensorPi.μ F (fun j : {j // j ≠ i} => X j.1) ≫
      LaxMonoidal.μ F _ _ := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_empty [IsEmpty ι] (X : ι → C) :
    tensorPi.μ F X ≫ F.map (empty X).hom =
      (empty (fun i => F.obj (X i))).hom ≫ LaxMonoidal.ε F := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_singleton [Subsingleton ι] (i : ι) (X : ι → C) :
    tensorPi.μ F X ≫ F.map (singleton i X).hom =
      (singleton i (fun j => F.obj (X j))).hom := by
  token_map_ext
  intro x
  simp

variable (ι) in
@[reassoc]
theorem μ_unitIso :
    tensorPi.map (fun _ : ι => LaxMonoidal.ε F) ≫
      tensorPi.μ F _ ≫ F.map (unitIso C ι).hom =
      (unitIso D ι).hom ≫ LaxMonoidal.ε F := by
  token_map_ext
  intro x
  simp

@[reassoc]
theorem μ_distribute (X Y : ι → C) :
    tensorPi.map (fun i => LaxMonoidal.μ F (X i) (Y i)) ≫
      tensorPi.μ F _ ≫ F.map (distribute X Y).hom =
      (distribute (fun i => F.obj (X i)) (fun i => F.obj (Y i))).hom ≫
      (tensorPi.μ F X ⊗ₘ tensorPi.μ F Y) ≫ LaxMonoidal.μ F _ _ := by
  token_map_ext
  intro x
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.tensorPi
