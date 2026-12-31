module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.CostDefs
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Cost of generic flags

Negative Lovász degree, normalized by dimension. We use this primarily
on neutral bundles, where it is the height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) [Coherent R] {A : Row R.B}

/-- Cost, in probability units. -/
def rowCost (x : R.generic A) : EReal :=
  ↑(A.dim⁻¹) * A.bdl.degree.cost (A.toScore x)

theorem dim_mul_rowCost (x : R.generic A) :
    ↑A.dim * R.rowCost x = A.bdl.degree.cost (A.toScore x) := by
  rw [rowCost, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ A.dim_ne_zero,
    EReal.coe_one, one_mul]

theorem rowCost_of_dim_one (hdim : A.dim = 1) (x : R.generic A) :
    R.rowCost x = A.bdl.degree.cost (A.toScore x) := by
  rw [rowCost, hdim, inv_one, EReal.coe_one, one_mul]

@[simp] theorem rowCost_zero (A : Row R.B) : R.rowCost (0 : R.generic A) = 0 := by
  simp only [rowCost, Degree.cost, Row.toScore_zero, Score2.toScore_zero,
    Degree.lovasz_zero, neg_zero, mul_zero]

theorem rowCost_ind (x : A.bdl.Cut) :
    R.rowCost (A.ofScore (Score2.ind x)) = ↑(A.dim⁻¹) * -A.bdl.d x := by
  rw [rowCost, Row.toScore_ofScore, Degree.cost]
  change ↑(A.dim⁻¹) * -A.bdl.degree.lovasz (Score.ind x) = _
  rw [Degree.lovasz_ind]
  rfl

theorem rowCost_dilate {t : ℝ} (ht : 0 ≤ t) (x : R.generic A) :
    R.rowCost (dilate t x) = ↑t * R.rowCost x := by
  simp only [rowCost, Degree.cost, Row.toScore_dilate, Score2.dilate_eq, Score2.toScore_scale,
    Degree.lovasz_scale _ _ ht]
  rw [mul_left_comm (t : EReal), mul_neg (t : EReal)]

theorem neutral_degree {X : R.Bundle} (h : X.Neutral) : X.degree.Neutral :=
  ⟨h.nonpos, le_antisymm (h.nonpos ⊤)
    (by simpa [h.deg] using X.deg_le_d_top)⟩

theorem rowCost_nonneg (h : A.bdl.Neutral) (x : R.generic A) : 0 ≤ R.rowCost x :=
  EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le))
    (EReal.neg_nonneg.mpr ((R.neutral_degree h).lovasz_nonpos _))

theorem rowCost_shift (h : A.bdl.Neutral) (x : R.generic A) (t : ℝ) :
    R.rowCost (shift x t) = R.rowCost x := by
  have n := R.neutral_degree h
  simp only [rowCost, Degree.cost, Row.toScore_shift, Score2.toScore_addConst,
    Degree.lovasz_addConst _ (n.admissible _), Degree.total, n.2, EReal.toReal_zero, mul_zero,
    EReal.coe_zero, add_zero]

/-- Clipping does not raise height on neutral rows. -/
theorem rowCost_clip (h : A.bdl.Neutral) (x : R.generic A) (t : ℝ) :
    R.rowCost (x ⊓ shift 0 t) ≤ R.rowCost x ∧ R.rowCost (x ⊔ shift 0 t) ≤ R.rowCost x := by
  have n := R.neutral_degree h
  let H := fun y : R.generic A => A.bdl.degree.lovasz (A.toScore y)
  have hz : H (shift 0 t) = 0 := by
    simp only [H, Row.toScore_shift, Score2.toScore_addConst,
      Degree.lovasz_addConst _ (n.admissible _), Degree.total, n.2, Row.toScore_zero,
      Score2.toScore_zero, Degree.lovasz_zero, EReal.toReal_zero, mul_zero,
      EReal.coe_zero, add_zero]
  have sm : Supermodular H := by
    intro a b
    simp only [H, OrderIso.map_sup, OrderIso.map_inf, Score2.toScore_sup, Score2.toScore_inf]
    exact n.supermodular_lovasz _ _
  have hl := sm x (shift 0 t)
  rw [hz, add_zero] at hl
  have suff (y) (hy : H x ≤ H y) : R.rowCost y ≤ R.rowCost x :=
    mul_le_mul_of_nonneg_left (EReal.neg_le_neg_iff.mpr hy)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le))
  exact ⟨suff _ (hl.trans (add_le_of_nonpos_left (n.lovasz_nonpos _))),
    suff _ (hl.trans (add_le_of_nonpos_right (n.lovasz_nonpos _)))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
