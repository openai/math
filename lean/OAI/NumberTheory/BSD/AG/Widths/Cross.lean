module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Cross widths

Real-bilinear polarization of `FMat.outer` on rows. For use in the BSD rank proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open FMat

lemma crossW_comm (x y : MarkRow) : crossW x y = crossW y x := by
  rw [crossW, crossW, add_comm, sub_right_comm]

lemma outer_add (x y : MarkRow) :
    outer (x+y) = outer x + outer y + crossW x y := by
  rw [crossW]
  abel

lemma crossW_apply (x y : MarkRow) (i j : Axis) :
    crossW x y i j = star (x i) * y j + star (y i) * x j := by
  simp only [crossW, FMat.sub_apply, outer_apply, Finsupp.add_apply, star_add]
  ring

lemma outer_sub (x y : MarkRow) :
    outer (x-y) = outer x + outer y - crossW x y := by
  ext i j : 1
  simp only [FMat.sub_apply, FMat.add_apply, outer_apply, crossW_apply, Finsupp.sub_apply, star_sub]
  ring

lemma crossW_self (x : MarkRow) : crossW x x = 2 • outer x := by
  rw [two_smul]
  ext i j : 1
  simp only [crossW_apply, FMat.add_apply, outer_apply]

@[simp] lemma crossW_zero_left (y : MarkRow) : crossW 0 y = 0 := by
  ext i j : 1; simp [crossW_apply]

@[simp] lemma crossW_zero_right (x : MarkRow) : crossW x 0 = 0 := by
  rw [crossW_comm, crossW_zero_left]

lemma crossW_add_left (x y z : MarkRow) :
    crossW (x+y) z = crossW x z + crossW y z := by
  ext i j : 1
  simp only [FMat.add_apply, crossW_apply, Finsupp.add_apply, star_add]
  ring

lemma crossW_add_right (x y z : MarkRow) :
    crossW x (y+z) = crossW x y + crossW x z := by
  rw [crossW_comm, crossW_add_left, crossW_comm y, crossW_comm z]

section smul
variable {S : Type*} [CommSemiring S] [StarRing S] [TrivialStar S] [Algebra S ℂ]
  [StarModule S ℂ]

lemma crossW_smul_left (c : S) (x y : MarkRow) :
    crossW (c • x) y = c • crossW x y := by
  ext i j : 1
  simp only [crossW_apply, FMat.smul_apply, Finsupp.smul_apply, star_smul, star_trivial,
    smul_mul_assoc, mul_smul_comm, smul_add]

lemma crossW_smul_right (x : MarkRow) (c : S) (y : MarkRow) :
    crossW x (c • y) = c • crossW x y := by
  rw [crossW_comm, crossW_smul_left, crossW_comm]

end smul

lemma crossW_smul_left_eq_right (c : ℂ) (x y : MarkRow) :
    crossW (c • x) y = crossW x (star c • y) := by
  ext i j : 1
  simp only [crossW_apply, Finsupp.smul_apply, smul_eq_mul, star_mul, star_star]
  ring

/-- Cross width as a real bilinear map. -/
def crossWL : MarkRow →ₗ[ℝ] MarkRow →ₗ[ℝ] Width :=
  LinearMap.mk₂ ℝ crossW crossW_add_left crossW_smul_left crossW_add_right
    (fun c x y => crossW_smul_right x c y)

@[simp] lemma crossWL_apply (x y : MarkRow) : crossWL x y = crossW x y := rfl

lemma crossW_neg_left (x y : MarkRow) : crossW (-x) y = -crossW x y :=
  map_neg (crossWL.flip y) x

lemma crossW_neg_right (x y : MarkRow) : crossW x (-y) = -crossW x y :=
  map_neg (crossWL x) y

lemma crossW_sub_left (x y z : MarkRow) :
    crossW (x-y) z = crossW x z - crossW y z :=
  map_sub (crossWL.flip z) x y

lemma crossW_sub_right (x y z : MarkRow) :
    crossW x (y-z) = crossW x y - crossW x z :=
  map_sub (crossWL x) y z

lemma crossW_sum_left {ι : Type*} (s : Finset ι) (x : ι → MarkRow) (y : MarkRow) :
    crossW (∑ i ∈ s, x i) y = ∑ i ∈ s, crossW (x i) y :=
  map_sum (crossWL.flip y) x s

lemma crossW_sum_right {ι : Type*} (x : MarkRow) (s : Finset ι) (y : ι → MarkRow) :
    crossW x (∑ i ∈ s, y i) = ∑ i ∈ s, crossW x (y i) :=
  map_sum (crossWL x) y s

@[simp] lemma star_crossW (x y : MarkRow) : star (crossW x y) = crossW x y := by
  ext i j : 1
  simp only [FMat.star_apply, crossW_apply, star_add, star_mul, star_star]
  rw [add_comm]

lemma FMat.In.crossW {J : Scope} {x y : MarkRow}
    (hx : x.support ⊆ J) (hy : y.support ⊆ J) :
    (crossW x y).In J :=
  let h : (x+y).support ⊆ J :=
    (Finsupp.support_add).trans (Finset.union_subset hx hy)
  In.sub (In.sub (In.outer h) (In.outer hx)) (In.outer hy)

lemma crossW_row_smul_row (i j : Axis) (c : ℂ) :
    crossW i.row (c • j.row) = single i j c + single j i (star c) := by
  ext p q : 1
  rw [FMat.add_apply, crossW_apply]
  apply congrArg₂ (· + ·)
  · by_cases hp : p = i
    · subst p; simp [Axis.row, Finsupp.single_apply, single_apply, eq_comm]
    · simp [Axis.row, Finsupp.single_apply, single_apply, hp]
  · by_cases hp : p = j
    · subst p; simp [Axis.row, Finsupp.single_apply, single_apply, eq_comm]
    · simp [Axis.row, Finsupp.single_apply, single_apply, hp]

lemma crossW_row (i j : Axis) :
    crossW i.row j.row = single i j (1 : ℂ) + single j i (1 : ℂ) := by
  simpa using crossW_row_smul_row i j 1

/-- Hermitian width coordinates by polarization. -/
lemma sum_crossW_row_smul_row {J : Scope} {W : Width}
    (hW : W.In J) (h : star W = W) :
    ∑ i ∈ J, ∑ j ∈ J, crossW i.row (W i j • j.row) = 2 • W := by
  simp only [crossW_row_smul_row, Finset.sum_add_distrib, hW.sum_single]
  rw [Finset.sum_comm]
  simp only [← FMat.star_apply, h, hW.sum_single, two_smul]

lemma sum_smul_crossW_row {J : Scope} {W : Width}
    (hW : W.In J) (h : star W = W) (hr : RealMatrix W) :
    ∑ i ∈ J, ∑ j ∈ J, (W i j).re • crossW i.row j.row = 2 • W := by
  rw [← sum_crossW_row_smul_row hW h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← crossW_smul_right, ← Complex.coe_smul,
    show ((W i j).re : ℂ) = W i j from Complex.ext rfl (hr i j).symm]

end OAI.NumberTheory.BSD
