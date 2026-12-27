module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.KnotVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-!

# Packets of tensor coordinates

A direct sum of images X_i ⊗ (Y,e_i). Constituent coordinates
are knots; multiplication of the resulting block matrices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot
open CategoryTheory Knot

variable {R : Type*} [Ring R] {ι : Type} [Fintype ι]

/-- Coordinates on a direct sum of tensors with a summand. -/
structure Span {X : ι → Raw R} {Y Z : Raw R}
    (e : ι → (Y ⟶ Y)) (B : ∀ i, Knot (X i) Y Z) : Prop where
  self i : (B i).hom ≫ (B i).inv = grid (𝟙 _) (e i)
  apart {i j} (ne : i ≠ j) : (B i).hom ≫ (B j).inv = 0
  total : ∑ i, (B i).inv ≫ (B i).hom = 𝟙 _

attribute [reassoc] Span.self Span.apart

section
variable (X : Raw R) {Y : Raw R} (u : Y ⟶ Y)

open Classical in
def weave : standard R (X.shape * Y.shape) ⟶ standard R (X.shape * Y.shape) :=
  if grid (𝟙 X) u ≫ grid (𝟙 X) u = grid (𝟙 X) u then grid (𝟙 X) u else 0

lemma weave_idem : weave X u ≫ weave X u = weave X u := by
  unfold weave; split
  · assumption
  · exact Limits.zero_comp

def ply : Raw R :=
  Raw.mk _ (weave X u).matrix (congrArg Proj.Hom.matrix (weave_idem ..))

end

section
variable [DecidableEq ι] (X : ι → Raw R) {Y : Raw R} (e : ι → (Y ⟶ Y))

def sum := Raw.sum (fun i => ply (X i) (e i))

def blade (i : ι) : Knot (X i) Y (sum X e) where
  hom :=
    let f := Raw.sumIncl (fun j => ply (X j) (e j)) i
    Raw.hom f.matrix (Matrix.mul_one _) f.left_matrix
  inv :=
    let f := Raw.sumProj (fun j => ply (X j) (e j)) i
    Raw.hom f.matrix f.right_matrix (Matrix.one_mul _)

variable {S T U : Subring R}

lemma span_blade (c : Cross S T U) (x : ∀ i, (X i).over S) (h : ∀ i, (e i).over T)
    (d : ∀ i, e i ≫ e i = e i) :
    Span e (blade X e) where
  self i := by
    rw [show grid (𝟙 (X i)) (e i) = weave (X i) (e i) by
      rw [weave, _root_.ite_eq_left]
      rw [grid_comp _ _ c (x i).id (h i), d, Category.id_comp]]
    have a := congrArg Proj.Hom.matrix
      (Raw.sumIncl_proj (X:=fun j => ply (X j) (e j)) i)
    exact Proj.Hom.ext_matrix a
  apart ne := by
    have a := congrArg Proj.Hom.matrix
      (Raw.sumIncl_proj_ne (X:=fun j => ply (X j) (e j)) ne)
    exact Proj.Hom.ext_matrix a
  total := Raw.sum_total (fun j => ply (X j) (e j))

lemma over_sum (x : ∀ i, (X i).over S) (h : ∀ i, (e i).over S) :
    (sum X e).over S := by
  apply Raw.sum_over; intro i
  change (weave ..).over S
  unfold weave; split
  · exact grid_over (x i).id (h i)
  · exact .zero

lemma over_blade (h : (sum X e).over S) (i) : (blade X e i).Over S :=
  ⟨fun x y => h x ⟨i,y⟩, fun x y => h ⟨i,x⟩ y⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot
