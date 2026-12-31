module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeBreak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Degree.HN

/-! # The upper convention in breaking at slope -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] (A B : R.Bundle)

private lemma rat (x) : A.Rational (A.hn.ge x) :=
  d_ne_bot.mp (A.degree.hn_ge_ne_bot x)

@[no_expose] def upperBreak (x : ℝ) : Break A x := by
  -- As in exists_break but specifying upper HN.
  let s := A.hn.ge x
  let v := A.sat s
  have q := A.rat x
  have : IsBundle v.quot := q.isSat.2
  refine ⟨.of v.obj,.of v.quot,v.incl,v.proj,v.short,?_⟩
  rw [dPlus_eq_profit, rank_eq_rk]
  have r := A.rank_fiber (A.sat (A.hn.ge x))
  rw [q.fiber_sat] at r
  apply EReal.coe_eq_coe_iff.mp
  have h := A.degree.opt_hn_ge x
  change A.d (A.hn.ge x) - (x * R.rank (A.hn.ge x).obj : ℝ) = _ at h
  rw [q.d_eq,r] at h
  rw [EReal.coe_sub]
  exact h

lemma upperBreak_map (x) (f : Mor A.obj B.obj) :
    ∃ g, (A.upperBreak x).proj ≫ₐ g = f ≫ₐ (B.upperBreak x).proj := by
  have h : f.push (A.sat (A.hn.ge x)) ≤ B.sat (B.hn.ge x) := by
    rw [(B.rat x).le_sat_iff,A.fiber_push B,(A.rat x).fiber_sat]
    exact A.map_hn B f x
  have k : f.Sends (A.sat (A.hn.ge x)) (B.sat (B.hn.ge x)) :=
    fun y hy => h ⟨y,hy,rfl⟩
  exact ⟨k.onQuot, k.proj_onQuot⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
