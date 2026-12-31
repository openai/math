module

import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked

/-!
# Completeness on local torsion
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : Place R) {X : v.Tors}

theorem len_sb (S : Sb X) :
    (Langlands.len v.Tors).sb S = Ranked.rk (v.forgetSb S) / v.weight := by
  rw [← v.forget_sub]
  exact congrArg (· / v.weight) (R.deg_iso
    (v.torsSub.incl_exact.leftExact.objComp_isIso S).iso)

theorem len_sbDist (S T : Sb X) :
    (Langlands.len v.Tors).sbDist S T = dist (v.forgetSb S) (v.forgetSb T) / v.weight := by
  rw [Length.sbDist, v.len_sb, v.len_sb, map_sup, map_inf, ← sub_div,
    ← rdist_eq]
  rfl

instance [Complete R] : LengthComplete v.Tors where
  complete X f hf := by
    have hc : CauchySeq (fun n => v.forgetSb (f n)) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N,hN⟩ := hf _ (div_pos hε v.weight_pos)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [← div_lt_div_iff_of_pos_right v.weight_pos, ← v.len_sbDist]
      exact hN i hi j hj
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨v.forgetSb.symm x, fun ε hε => ?_⟩
    simp only [v.len_sbDist, div_lt_iff₀ v.weight_pos, OrderIso.apply_symm_apply]
    exact Metric.tendsto_atTop.mp hx _ (mul_pos hε v.weight_pos)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
