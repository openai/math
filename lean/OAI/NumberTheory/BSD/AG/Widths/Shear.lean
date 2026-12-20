module

public import OAI.NumberTheory.BSD.AG.Widths.Restrict
public import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Fixed axes and elementary shears
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

/-- Axis unaltered as row and column of a transformation. -/
structure FixedAxis (A : Width) (i : Axis) : Prop where
  row : ∀ k, A i k = i.row k
  col : ∀ k, A k i = i.row k

namespace FixedAxis

lemma rf (h : FixedAxis A i) : A.rf i = i.row := Finsupp.ext h.row

lemma proj (hi : i ∈ J) : FixedAxis (projW J) i where
  row k := by rw [proj_apply, Axis.row_apply]; simp [hi, eq_comm]
  col k := by
    rw [proj_apply, Axis.row_apply]
    by_cases e : k = i <;> simp [e, hi]

lemma star (h : FixedAxis A i) : FixedAxis (star A) i where
  row k := by rw [star_apply, h.col, Axis.row_apply]; split <;> simp
  col k := by rw [star_apply, h.row, Axis.row_apply]; split <;> simp

lemma mul_row (h : FixedAxis A i) (B : Width) (k : Axis) :
    (A * B) i k = B i k := by
  change (A * B).rf i k = _
  rw [rf_mul, h.rf, Axis.row_vecMul]
  rfl

lemma mul_col (h : FixedAxis B i) (A : Width) (k : Axis) :
    (A * B) k i = A k i := by
  rw [← star_star (A*B), star_apply, star_mul, h.star.mul_row, star_apply, star_star]

lemma mul (ha : FixedAxis A i) (hb : FixedAxis B i) :
    FixedAxis (A * B) i where
  row k := by rw [ha.mul_row, hb.row]
  col k := by rw [hb.mul_col, ha.col]

lemma pullW_diag (h : FixedAxis A i) (W : Width) :
    pullW A W i i = W i i := by
  rw [pullW, h.mul_col, h.star.mul_row]

end FixedAxis

lemma Block.realSubst_of_fixed (ha : Block A) (hs : A.Cols J)
    (h : ∀ i ∈ J, i.div = false → FixedAxis A i) : RealSubst A where
  toBlock := ha
  lower := by
    intro i j hi hj
    by_cases e : j ∈ J
    · rw [(h j e hj).col, Axis.row_apply, ite_eq_right]
      rintro rfl
      simp [hi] at hj
    · exact hs e
  ordinary := by
    intro i j k hj ne nz
    have hj' : j ∈ J := by
      by_contra e
      exact nz (hs e)
    rw [(h j hj' hj).col, Axis.row_apply] at nz
    have : i = j := by_contra fun e => nz (ite_eq_right e)
    rw [this, (h j hj' hj).row, Axis.row_apply, ite_eq_right ne.symm]

lemma RatBlock.goodSubst_of_fixed (ha : RatBlock A) (hs : A.Cols J)
    (h : ∀ i ∈ J, i.div = false → FixedAxis A i) : GoodSubst A where
  toRatBlock := ha
  lower := (ha.realSubst_of_fixed hs h).lower
  ordinary := (ha.realSubst_of_fixed hs h).ordinary
  int := by
    intro i j hj
    by_cases e : j ∈ J
    · rw [(h j e hj).col, Axis.row_apply]; split <;> simp
    · rw [hs e]; exact ZI.zero_mem

/-- Add a row to a projection; often used with `i ∈ J` and `x i = 0`. -/
def shearW (J : Scope) (i : Axis) (x : MarkRow) : Width :=
  projW J + rowAt i x

@[simp] lemma shearW_zero (J : Scope) (i : Axis) :
    shearW J i 0 = projW J := by simp [shearW]

lemma FMat.In.shearW (hi : i ∈ J) (hx : x.support ⊆ J) : (shearW J i x).In J :=
  .add .proj (.rowAt hi hx)

lemma shearW_mul (hi : i ∈ J) (hx : x.support ⊆ J) (he : x i = 0) (y : MarkRow) :
    shearW J i x * shearW J i y = shearW J i (x+y) := by
  rw [shearW, shearW, shearW, add_mul,
    (Rows.add In.proj.1 (.rowAt hi)).proj_mul, FMat.mul_add,
    (Cols.rowAt hx).mul_proj, rowAt_mul, vecMul_rowAt, he, zero_smul,
    rowAt_zero, add_zero, rowAt_add, add_assoc, add_comm (rowAt i y)]

lemma shearW_mul_neg (hi : i ∈ J) (hx : x.support ⊆ J) (he : x i = 0) :
    shearW J i x * shearW J i (-x) = projW J := by
  rw [shearW_mul hi hx he, add_neg_cancel, shearW_zero]

lemma shearW_neg_mul (hi : i ∈ J) (hx : x.support ⊆ J) (he : x i = 0) :
    shearW J i (-x) * shearW J i x = projW J := by
  rw [shearW_mul hi (by simpa) (by simp [he]), neg_add_cancel, shearW_zero]

lemma FixedAxis.shearW (hj : j ∈ J) (ne : j ≠ i) (hx : x j = 0) :
    FixedAxis (shearW J i x) j where
  row k := by rw [BSD.shearW, FMat.add_apply, (FixedAxis.proj hj).row, rowAt_apply, ite_eq_right ne, add_zero]
  col k := by
    rw [BSD.shearW, FMat.add_apply, (FixedAxis.proj hj).col, rowAt_apply]
    simp [hx]

lemma RealMatrix.rowAt (i : Axis) (h : ∀ j, (x j).im = 0) : RealMatrix (rowAt i x) := by
  intro j k
  rw [rowAt_apply]
  split
  · exact h _
  · rfl

lemma RealMatrix.shearW (h : ∀ j, (x j).im = 0) : RealMatrix (shearW J i x) :=
  .add .proj (.rowAt i h)

lemma BlockRow.shearW (h : BlockRow i.color x) : Block (shearW J i x) :=
  .add .proj (h.rowAt rfl)

lemma RatRow.shearW (h : RatRow i.color x) : RatBlock (shearW J i x) :=
  .add .proj (h.rowAt rfl)

lemma AGRow.shearW (h : AGRow t i.color x) (hi : i.isDiv t = false) :
    AGSubst t t (shearW J i x) :=
  .add .proj (h.rowAt rfl hi)

lemma RealRowIn.shearW (h : RealRowIn J i.color x) (hi : i.div = true) :
    RealSubst (shearW J i x) := by
  refine h.1.shearW.realSubst_of_fixed (Cols.add In.proj.2 (.rowAt h.2)) ?_
  intro j hj gj
  exact .shearW hj (by rintro rfl; simp [hi] at gj) (h.1.divided gj)

lemma GoodRowIn.shearW (h : GoodRowIn J i.color x) (hi : i.div = true) :
    GoodSubst (shearW J i x) := by
  refine h.1.toRatRow.shearW.goodSubst_of_fixed (Cols.add In.proj.2 (.rowAt h.2)) ?_
  intro j hj gj
  exact .shearW hj (by rintro rfl; simp [hi] at gj) (h.1.divided gj)

lemma FMat.Cols.mul_shearW_apply (ha : A.Cols J) (i : Axis) (x : MarkRow) (j k : Axis) :
    (A * shearW J i x) j k = A j k + A j i * x k := by
  rw [shearW, mul_add, ha.mul_proj, FMat.add_apply, mul_rowAt_apply]

lemma FMat.Rows.star_shearW_mul_apply (ha : A.Rows J) (i : Axis) (x : MarkRow) (j k : Axis) :
    (Star.star (shearW J i x) * A) j k = A j k + Star.star (x j) * A i k := by
  rw [← star_star (Star.star (shearW J i x) * A), star_apply, star_mul, star_star,
    (show (Star.star A).Cols J from ha.adj).mul_shearW_apply, star_add, star_mul, star_apply, star_apply, star_star, star_star]

lemma FMat.In.pullW_shearW_apply (hw : W.In J) (i : Axis) (x : MarkRow) (j k : Axis) :
    BSD.pullW (BSD.shearW J i x) W j k =
      W j k + Star.star (x j) * W i k + (W j i + Star.star (x j) * W i i) * x k := by
  rw [BSD.pullW, (hw.2.mul).mul_shearW_apply, hw.1.star_shearW_mul_apply,
    hw.1.star_shearW_mul_apply]

lemma RealMatrix.vecMul (h : RealMatrix A) (hx : ∀ i, (x i).im = 0) :
    ∀ i, (A.vecMul x i).im = 0 := by
  intro i
  obtain ⟨I, hI⟩ := A.exists_rows
  rw [hI.vecMul_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Complex.mul_im, hx, h, mul_zero, zero_mul, add_zero]

end OAI.NumberTheory.BSD
