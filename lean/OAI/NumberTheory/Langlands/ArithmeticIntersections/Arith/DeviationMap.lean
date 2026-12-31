module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # Deviation under strong extension or degree scaling -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

namespace Map.Strong

variable {m : Map R S} (h : m.Strong)
variable (A : R.Bundle) (x : ℝ)
include h

theorem dPlus : (m.bundle A).dPlus x = A.dPlus x :=
  congrArg EReal.toReal (h A [] x)

theorem dNeg : (m.bundle A).dNeg x = A.dNeg x := by
  rw [Bundle.dNeg, Bundle.dNeg, h.dPlus]
  have hr : (m.bundle A).rank = A.rank := m.rank_eq _
  have hd : (m.bundle A).deg = A.deg := m.deg_eq _
  rw [hr, hd]

theorem dAbs : (m.bundle A).dAbs x = A.dAbs x := by
  rw [Bundle.dAbs, Bundle.dAbs, h.dPlus, h.dNeg]

end Map.Strong

namespace AddMap.Affine

variable [R.Coherent] [S.Coherent]
variable {m : AddMap R S} {c : ℝ}
variable (h : m.Affine c 0) (hc : 0 < c) (hr : ∀ X, S.rank (m.g X) = R.rank X)
include h hc hr

theorem dPlus_ge (A : R.Bundle) (x : ℝ) :
    c * A.dPlus x ≤ (m.bundle A).dPlus (c*x) := by
  refine (le_div_iff₀' hc).mp (A.dPlus_le_of_monic fun X f hf => (le_div_iff₀' hc).mpr ?_)
  apply le_trans _ ((m.bundle A).monic_le_dPlus (m.exactC.map_monic hf) (c*x))
  rw [h X, show S.rk (m.c X) = R.rk X from (S.rank_iso (m.fiber.app X)).trans (hr _)]
  exact le_of_eq (by ring)

theorem dNeg_ge (A : R.Bundle) (x : ℝ) :
    c * A.dNeg x ≤ (m.bundle A).dNeg (c*x) := by
  have er : (m.bundle A).rank = A.rank := hr _
  have ed : (m.bundle A).deg = c * A.deg := by simpa using! h A.obj
  rw [Bundle.dNeg, Bundle.dNeg, er, ed, mul_sub, mul_sub, mul_assoc]
  exact sub_le_sub_right (h.dPlus_ge hc hr _ _) _

theorem dAbs_ge (A : R.Bundle) (x : ℝ) :
    c * A.dAbs x ≤ (m.bundle A).dAbs (c*x) := by
  rw [Bundle.dAbs, Bundle.dAbs, mul_add]
  exact add_le_add (h.dPlus_ge hc hr _ _) (h.dNeg_ge hc hr _ _)

/-- Exact scaling if there is a rescaling map back. -/
theorem dAbs_eq {n : AddMap S R} (k : n.Affine c⁻¹ 0)
    (kr : ∀ X, R.rank (n.g X) = S.rank X)
    (A : R.Bundle) (i : IsoA (n.c (m.c A.obj)) A.obj) (x : ℝ) :
    (m.bundle A).dAbs (c*x) = c * A.dAbs x := by
  refine le_antisymm ((inv_mul_le_iff₀ hc).mp ?_) (h.dAbs_ge hc hr _ _)
  have e := k.dAbs_ge (inv_pos.mpr hc) kr (m.bundle A) (c*x)
  rwa [inv_mul_cancel_left₀ hc.ne', Bundle.dAbs_iso _ A i] at e

end AddMap.Affine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
