module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot.Multiknot

/-!

# Multiknot matrix products

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Multiknot
open CategoryTheory Knot

variable {R : Type*} [Ring R] {ι : Type} [Fintype ι]
variable {X : ι → Raw R} {Y Z : Raw R}

structure Law (S T U : Subring R) (e : ι → (Y ⟶ Y)) (B : ∀ i, Knot (X i) Y Z) : Prop
    extends Span e B where
  cross : Cross S T U
  left i : (X i).over S
  right : Y.over T
  cut i : (e i).over T

variable {e : ι → (Y ⟶ Y)} {B : ∀ i, Knot (X i) Y Z}

open Proj in
lemma Span.push (h : Span e B) {R' : Type*} [Ring R'] (φ : R →+* R') :
    Span (fun i => (Raw.baseChange φ).map (e i)) (fun i => (B i).push φ) where
  self i := Hom.ext_matrix (by
    rw [Hom.matrix_comp, hom_push, inv_push, ← Matrix.map_mul,
      ← Hom.matrix_comp,h.self,grid_matrix,push_mkron]
    rfl)
  apart ne := Hom.ext_matrix (by
    rw [Hom.matrix_comp, hom_push, inv_push, ← Matrix.map_mul,
      ← Hom.matrix_comp,h.apart ne,Hom.matrix_zero,Matrix.map_zero,Hom.matrix_zero]
    exact map_zero _)
  total := by
    rw [← (Raw.baseChange φ).map_id, ← h.total, Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => Hom.ext_matrix (by
      rw [Hom.matrix_comp,hom_push,inv_push, ← Matrix.map_mul]
      rfl)

namespace Law
variable {S T U : Subring R} (h : Law S T U e B)
  {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Raw R}
  (K : Knot X₁ Y₁ Z₁) (L : Knot X₂ Y₂ Z₂)
include h

lemma crush (i) : (B i).hom ≫ (B i).inv ≫ (B i).hom = (B i).hom := by
  have a : (B i).hom ≫ 𝟙 _ = (B i).hom := Category.comp_id _
  rw [← h.total,Preadditive.comp_sum,Finset.sum_eq_single i] at a
  · exact a
  · intro j _ n
    rw [h.apart_assoc n.symm,Limits.zero_comp]
  · simp

@[reassoc] lemma absorb_hom (i) :
    grid (𝟙 (X i)) (e i) ≫ (B i).hom = (B i).hom := by
  rw [← h.self,Category.assoc,h.crush]

@[reassoc] lemma inv_absorb (i) :
    (B i).inv ≫ grid (𝟙 (X i)) (e i) = (B i).inv := by
  have a : 𝟙 _ ≫ (B i).inv = (B i).inv := Category.id_comp _
  rw [← h.total,Preadditive.sum_comp,Finset.sum_eq_single i,Category.assoc,h.self] at a
  · exact a
  · intro j _ n
    rw [Category.assoc,h.apart n,Limits.comp_zero]
  · simp

lemma enter (i) {f : X₁ ⟶ X i} (hf : f.over S) (u : Y₁ ⟶ Y) :
    K.map (B i) f u = K.map (B i) f (u ≫ e i) := by
  rw [Knot.map, ← h.absorb_hom,grid_comp_assoc _ _ h.cross hf (h.cut i),Category.comp_id]
  rfl

lemma leave (i) (f : X i ⟶ X₂) {u : Y ⟶ Y₂} (hu : u.over T) :
    (B i).map L f u = (B i).map L f (e i ≫ u) := by
  rw [Knot.map, ← h.inv_absorb,Category.assoc,
    grid_comp_assoc _ _ h.cross (h.left i).id hu, Category.id_comp]
  rfl

lemma map_id (i) :
    (B i).map (B i) (𝟙 _) (𝟙 _) = (B i).inv ≫ (B i).hom := by
  rw [h.enter _ _ (h.left i).id,Category.id_comp,Knot.map,h.absorb_hom]

lemma sum_id :
    ∑ i, (B i).map (B i) (𝟙 _) (𝟙 _) = 𝟙 _ := by
  simp only [h.map_id,h.total]

lemma chain (i) {f : X₁ ⟶ X i} (hf : f.over S) (u : Y₁ ⟶ Y)
    (g : X i ⟶ X₂) {v : Y ⟶ Y₂} (hv : v.over T) :
    K.map (B i) f u ≫ (B i).map L g v = K.map L (f ≫ g) (u ≫ e i ≫ v) := by
  unfold Knot.map
  rw [Category.assoc, Category.assoc,h.self_assoc,
    grid_comp_assoc _ _ h.cross (h.left i).id hv,
    grid_comp_assoc _ _ h.cross hf ((h.cut i).comp hv),Category.id_comp]

lemma miss {i j} (n : i ≠ j) (f : X₁ ⟶ X i) (u : Y₁ ⟶ Y) (g : X j ⟶ X₂) (v : Y ⟶ Y₂) :
    K.map (B i) f u ≫ (B j).map L g v = 0 := by
  simp [Knot.map,h.apart_assoc n]

end Law
end BSD.Log.Multiknot

namespace BSD.Log
open CategoryTheory

lemma sum_comp_sum {C : Type*} [Category* C] [Preadditive C] {ι : Type*} [Fintype ι]
    {X Y Z : C} {f : ι → (X ⟶ Y)} {g : ι → (Y ⟶ Z)} {u : ι → (X ⟶ Z)}
    (miss : ∀ i j, i ≠ j → f i ≫ g j = 0) (hit : ∀ i, f i ≫ g i = u i) :
    (∑ i, f i) ≫ (∑ i, g i) = ∑ i, u i := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · exact hit i
  · exact fun j _ n => miss i j n.symm
  · simp
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
