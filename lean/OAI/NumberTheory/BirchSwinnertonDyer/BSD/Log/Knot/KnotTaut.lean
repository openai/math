module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotColumns

/-!
# Matching a row system to a proposed knot

Suppose columns for a pair of coordinates and a triple of objects are given.
Here is a criterion on the two matrices of a knot simultaneously implying
tightness and both coordinate formulas: check both matrices on **rows**.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Knot
open CategoryTheory Module

variable {R k V : Type*} [Ring R] [Field k] [Algebra k R] [AddCommGroup V] [Module k V]
  {S T W : Subring R}
  {X Y U Z A : Raw R}

open Proj

theorem grid_sum₂ {ι : Type*} (s : Finset ι) (f : X ⟶ Z) (g : ι → (U ⟶ Y)) :
    grid f (∑ i ∈ s, g i) = ∑ i ∈ s, grid f (g i) :=
  map_sum ({ toFun := grid f
             map_zero' := Hom.ext_matrix (Matrix.ext fun _ _ => mul_zero _)
             map_add' := fun _ _ => Hom.ext_matrix (Matrix.ext fun _ _ => mul_add ..) }
    : (U ⟶ Y) →+ (standard R (X.shape * U.shape) ⟶ standard R (Z.shape * Y.shape))) g s

private theorem detect_grid
    {D : Columns k V U Y} (hd : D.Over T) {L : Knot X U A} (hl : L.Tight)
    (hc : Cross S T W) (hx : X.over S)
    {a b : Z ⟶ standard R (X.shape * Y.shape)}
    (e : ∀ u, a ≫ grid (𝟙 X) (D.row u) ≫ L.hom =
      b ≫ grid (𝟙 X) (D.row u) ≫ L.hom) :
    a ≫ grid (𝟙 X) (𝟙 Y) = b ≫ grid (𝟙 X) (𝟙 Y) := by
  obtain ⟨ι,i,t,h⟩ := D.span
  rw [← h, grid_sum₂, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have s := congrArg (fun f => f ≫ L.inv ≫ grid (𝟙 X) (D.col (t j))) (e (t.coord j))
  simp only [Category.assoc, hl.hom_inv_assoc, grid_comp _ _ hc hx.id (hd.col _), Category.id_comp] at s
  exact s

variable {D : Columns k V U Y} {C : Columns k V A Z} {K : Knot X Y Z} {L : Knot X U A}

/-- Row test on hom and inv. -/
structure Taut (K : Knot X Y Z) (L : Knot X U A)
    (D : Columns k V U Y) (C : Columns k V A Z) : Prop where
  write u : K.hom ≫ C.row u = grid (𝟙 X) (D.row u) ≫ L.hom
  read u : K.map L (𝟙 X) (D.row u) = C.row u
  snap : K.inv ≫ grid (𝟙 X) (𝟙 Y) = K.inv

namespace Taut

variable (h : K.Taut L D C)
include h

theorem tight (hl : L.Tight) (hc : Cross S T W) (hx : X.over S)
    (hd : D.Over T) : K.Tight where
  inv_hom := C.row_ext fun u => by
    rw [Category.assoc, h.write, Category.id_comp]
    exact h.read u
  hom_inv := by
    have E (u) : (K.hom ≫ K.inv) ≫ grid (𝟙 X) (D.row u) ≫ L.hom =
        (𝟙 _) ≫ grid (𝟙 X) (D.row u) ≫ L.hom := by
      rw [Category.assoc, ← map, h.read, h.write, Category.id_comp]
    simpa [h.snap] using detect_grid hd hl hc hx E

theorem col (hl : L.Tight) (hc : Cross S T W) (hx : X.over S) (hd : D.Over T) (v : V) :
    L.map K (𝟙 X) (D.col v) = C.col v :=
  C.row_ext fun u => by
    rw [C.col_row, ← h.read]
    exact ((h.tight hl hc hx hd).columns hl hc hx hd).col_row v u

end Taut
end BSD.Log.Knot

namespace BSD.Log.Knot
open CategoryTheory Proj

theorem Tight.of_push {R R' : Type*} [Ring R] [Ring R']
    {X Y Z : Raw R} {K : Knot X Y Z} {φ : R →+* R'}
    (h : (K.push φ).Tight) (e : Function.Injective φ) :
    K.Tight where
  inv_hom := by
    apply Hom.ext_matrix
    suffices ((K.inv ≫ K.hom).matrix.map φ) = (Hom.matrix (𝟙 Z)).map φ from
      Matrix.ext fun i j => e (congrArg (· i j) this)
    rw [Hom.matrix_comp,Matrix.map_mul]
    exact congrArg Hom.matrix h.inv_hom
  hom_inv := by
    apply Hom.ext_matrix
    suffices ((K.hom ≫ K.inv).matrix.map φ) = (grid (𝟙 X) (𝟙 Y)).matrix.map φ from
      Matrix.ext fun i j => e (congrArg (· i j) this)
    rw [Hom.matrix_comp,Matrix.map_mul,grid_matrix,push_mkron]
    exact congrArg Hom.matrix h.hom_inv

end BSD.Log.Knot

end OAI.NumberTheory.BirchSwinnertonDyer
