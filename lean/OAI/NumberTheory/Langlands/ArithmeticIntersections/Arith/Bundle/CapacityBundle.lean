module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.Capacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Comparing capacities
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] (A : R.Bundle)

theorem capacity_eq_dPlus (w : ℝ) : R.capacity w A.obj = A.dPlus (-w) := by
  apply le_antisymm
  · refine R.capacity_le fun S => ?_
    simpa [chi] using A.sb_le_dPlus (-w) S
  · refine A.dPlus_le_of_monic fun _ _ hf => ?_
    simpa [chi] using R.monic_le_capacity w hf

theorem capacity_eq_profit (w : ℝ) : R.capacity w A.obj = A.degree.profit (-w) :=
  (A.capacity_eq_dPlus w).trans (A.dPlus_eq_profit _)

theorem capacity_sub_chi (w : ℝ) : R.capacity w A.obj - R.chi w A.obj = A.dNeg (-w) := by
  simp [dNeg, chi, deg, capacity_eq_dPlus, rank_eq_rk]

theorem capacity_sb_le (w : ℝ) (S : Sb A.obj) :
    R.capacity w S.obj ≤ A.degree.capacity (A.fiber S) w := by
  refine R.capacity_le fun T => ?_
  let f := T.incl ≫ₐ S.incl
  have hf : f.Monic := T.incl_monic.seq S.incl_monic
  have h : f.range ≤ S := (Mor.range_seq_le _ _).trans S.range_incl.le
  let e := f.range.incl_monic.iso hf f.range.range_incl
  rw [chi, ← R.deg_iso e, ← R.rk_iso e, ← A.rank_fiber]
  exact A.degree.le_capacity w (A.monotone_fiber h) (A.deg_le_d_fiber _)

theorem Rational.capacity_sat {A : R.Bundle} {X : A.Cut} (h : A.Rational X) (w : ℝ) :
    R.capacity w (A.sat X).obj = A.degree.capacity X w := by
  apply le_antisymm
  · simpa only [h.fiber_sat] using A.capacity_sb_le w (A.sat X)
  refine A.degree.capacity_le_of_forall fun Y hy d hd => ?_
  have hY : A.Rational Y := d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hd).ne'
  have : d ≤ R.deg (A.sat Y).obj := EReal.coe_le_coe_iff.mp (hd.trans hY.d_eq.le)
  change d + w * R.rank Y.obj ≤ _
  rw [← hY.fiber_sat, A.rank_fiber]
  exact le_trans (add_le_add this le_rfl)
    (R.monic_le_capacity w (Sb.ofLE_monic ((hY.sat_le_sat h).mpr hy)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
