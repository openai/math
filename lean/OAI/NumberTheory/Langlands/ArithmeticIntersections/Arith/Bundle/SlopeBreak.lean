module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Bundle slope breaks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

/-- A bundle short exact sequence breaking at slope `x`. -/
structure Break (A : R.Bundle) (x : ℝ) where
  high : R.Bundle
  low : R.Bundle
  incl : Mor high.obj A.obj
  proj : Mor A.obj low.obj
  short : ShortExactA incl proj
  peak : high.deg - x * high.rank = A.dPlus x

variable [Coherent R]

theorem exists_break (A : R.Bundle) (x : ℝ) : Nonempty (Break A x) := by
  obtain ⟨s,h⟩ := A.degree.exists_isOpt x
  have q : A.Rational s := d_ne_bot.mp h.ne_bot
  let v := A.sat s
  have : IsBundle v.quot := q.isSat.2
  refine ⟨⟨.of v.obj,.of v.quot,v.incl,v.proj,v.short,?_⟩⟩
  rw [dPlus_eq_profit, rank_eq_rk]
  have r : R.rank s.obj = R.rk v.obj := by
    simpa only [v,q.fiber_sat] using A.rank_fiber v
  apply EReal.coe_eq_coe_iff.mp
  change A.d s - (x * R.rank s.obj : ℝ) = _ at h
  rw [q.d_eq,r] at h
  rw [EReal.coe_sub]
  exact h

namespace Break

variable {A : R.Bundle} {x : ℝ} (s : Break A x)

omit [Coherent R] in
theorem degree : A.deg = s.high.deg + s.low.deg := R.deg_exact s.short

omit [Coherent R] in
theorem weight : A.rank = s.high.rank + s.low.rank := by
  simp only [rank_eq_rk,R.rk_exact s.short]

omit [Coherent R] in
theorem valley : x * s.low.rank - s.low.deg = A.dNeg x := by
  rw [dNeg, ← s.peak,s.degree,s.weight]
  ring

omit [Coherent R] in
theorem rankHigh : s.high.rank ≤ A.rank :=
  s.weight.symm ▸ le_add_of_nonneg_right (R.rank_nonneg _)

omit [Coherent R] in
theorem rankLow : s.low.rank ≤ A.rank :=
  s.weight.symm ▸ le_add_of_nonneg_left (R.rank_nonneg _)


theorem plusHigh (y) : s.high.dPlus y ≤ A.dPlus y :=
  s.high.dPlus_monic A s.short.monic y

theorem negLow (y) : s.low.dNeg y ≤ A.dNeg y :=
  A.dNeg_epic _ s.short.epic y

theorem high_zero : s.high.dNeg x = 0 :=
  le_antisymm (by
    rw [dNeg,s.peak]
    exact sub_nonpos.mpr (s.plusHigh x)) (s.high.dNeg_nonneg x)

theorem low_zero : s.low.dPlus x = 0 :=
  le_antisymm (by
    have h := s.negLow x
    rw [← s.valley,dNeg] at h
    linarith) (s.low.dPlus_nonneg x)

theorem deviations (y) :
    A.dPlus y = s.high.dPlus y + s.low.dPlus y ∧
      A.dNeg y = s.high.dNeg y + s.low.dNeg y := by
  rcases le_total y x with h | h
  · have z : s.high.dNeg y ≤ 0 := (s.high.dNeg_monotone h).trans s.high_zero.le
    have e := (s.high.dNeg_short A s.low s.short y).antisymm
      (add_le_of_nonpos_of_le z (s.negLow y))
    refine ⟨?_,e⟩
    rw [dNeg,dNeg,dNeg,s.degree,s.weight] at e; linarith
  · have z : s.low.dPlus y ≤ 0 := (s.low.dPlus_antitone h).trans s.low_zero.le
    have e := (s.high.dPlus_exact A s.low s.short.monic s.short.exact y).antisymm
      (add_le_of_le_of_nonpos (s.plusHigh y) z)
    refine ⟨e,?_⟩
    rw [dNeg,dNeg,dNeg,e,s.degree,s.weight]; ring

theorem plusLow (y) : s.low.dPlus y ≤ A.dPlus y := by
  rw [(s.deviations y).1]
  exact le_add_of_nonneg_left (dPlus_nonneg ..)

theorem negHigh (y) : s.high.dNeg y ≤ A.dNeg y := by
  rw [(s.deviations y).2]
  exact le_add_of_nonneg_right (dNeg_nonneg ..)

end Break

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
