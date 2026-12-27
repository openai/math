module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesCell
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Module.BigOperators

/-!
# Incidence formula on generalized elements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {ι : Type w} [Preorder ι] (c : Cell ι)
  {C : Type u} [Category.{v} C] [Preadditive C] (X : ι ⥤ C)

open Classical in
/-- Incidence scaled map, zero if indices not ordered. -/
def edge (i j : ι) : X.obj i ⟶ X.obj j :=
  if h : i ≤ j then c.inc i j • X.map (homOfLE h) else 0

variable {A : C}

/-- Cellular coboundary applied to a generalized element. -/
def δ (g : ∀ i, A ⟶ X.obj i) (j : ι) : A ⟶ X.obj j :=
  ∑ i ∈ c.faces j, g i ≫ c.edge X i j

lemma edge_zero {i j} (h : c.inc i j = 0) : c.edge X i j = 0 := by simp [edge, h]
lemma edge_of_le {i j} (h : i ≤ j) :
    c.edge X i j = c.inc i j • X.map (homOfLE h) := by simp [edge, h]

open Preadditive

lemma sum_edge (i k : ι) :
    ∑ j ∈ c.faces k, c.edge X i j ≫ c.edge X j k = 0 := by
  classical
  let g : X.obj i ⟶ X.obj k := if h : i ≤ k then X.map (homOfLE h) else 0
  calc
    _ = ∑ j ∈ c.faces k, (c.inc i j * c.inc j k) • g := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := c.le (c.mem_faces.mp hj)
      by_cases h : c.inc i j = 0
      · simp [c.edge_zero _ h, h]
      have hij := c.le h
      dsimp only [g]
      rw [c.edge_of_le _ hij, c.edge_of_le _ hjk, zsmul_comp, comp_zsmul,
        ← X.map_comp, homOfLE_comp, _root_.dite_eq_left (hij.trans hjk), mul_smul]
    _ = 0 := by rw [← Finset.sum_smul, c.sum_inc_mul_inc i k _ (by rfl), zero_smul]

variable (g g' : ∀ i, A ⟶ X.obj i)

lemma δ_eq_sum (j) (s : Finset ι) (hs : c.faces j ⊆ s) :
    c.δ X g j = ∑ i ∈ s, g i ≫ c.edge X i j :=
  Finset.sum_subset hs (fun _ _ h => by
    simp [c.edge_zero _ (not_ne_iff.mp (mt c.mem_faces.mpr h))])

lemma δ_congr (j) (h : ∀ i, c.inc i j ≠ 0 → g i = g' i) : c.δ X g j = c.δ X g' j :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (c.mem_faces.mp hi)])

lemma comp_δ {B : C} (f : B ⟶ A) (j) :
    f ≫ c.δ X g j = c.δ X (fun i => f ≫ g i) j := by
  simp [δ, comp_sum]

lemma δ_add (j) :
    c.δ X (fun i => g i + g' i) j = c.δ X g j + c.δ X g' j := by
  simp [δ, add_comp, Finset.sum_add_distrib]

lemma δ_zsmul (k : ℤ) (j) :
    c.δ X (fun i => k • g i) j = k • c.δ X g j := by
  simp [δ, Finset.smul_sum]

@[simp] lemma δ_δ (k) : c.δ X (c.δ X g) k = 0 := by
  classical
  let s := (c.faces k).biUnion c.faces
  calc
    _ = ∑ j ∈ c.faces k, ∑ i ∈ s, g i ≫ c.edge X i j ≫ c.edge X j k := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [c.δ_eq_sum X g j s (fun i hi => Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)]
      simp [sum_comp]
    _ = 0 := by
      rw [Finset.sum_comm]
      simp [← comp_sum, sum_edge]

lemma δ_zero (j) (hg : ∀ i, c.inc i j ≠ 0 → g i = 0) : c.δ X g j = 0 :=
  Finset.sum_eq_zero (fun i hi => by rw [hg i (c.mem_faces.mp hi), zero_comp])

variable {X} {Y : ι ⥤ C} (f : X ⟶ Y)

lemma edge_naturality (i j) :
    c.edge X i j ≫ f.app j = f.app i ≫ c.edge Y i j := by
  unfold edge
  split
  · rw [zsmul_comp, comp_zsmul, f.naturality]
  · simp

lemma δ_naturality (j) :
    c.δ X g j ≫ f.app j = c.δ Y (fun i => g i ≫ f.app i) j := by
  simp [δ, sum_comp, edge_naturality]

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
