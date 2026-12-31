module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.Degree.HNMatch

/-! # Slope filtrations in strong extensions -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong

variable {R S : Arith} [Coherent R] [Coherent S] {m : Map R S} (h : m.Strong)
variable (A : R.Bundle)
include h

theorem profit : (m.bundle A).degree.profit = A.degree.profit := by
  funext t
  have he := h A [] t
  rw [List.map_nil, Bundle.tiltSup_nil, Bundle.tiltSup_nil, Bundle.dPlus_eq_profit,
    Bundle.dPlus_eq_profit] at he
  exact EReal.coe_eq_coe_iff.mp he

theorem slope : (m.bundle A).slope = A.slope :=
  Degree.profit_eq_iff_law_eq.mp (h.profit A)

theorem hn_ge (t : ℝ) : (m.bundle A).hn.ge t = m.g.sub (A.hn.ge t) :=
  Degree.match_ge (h.profit A) (m.rk_g_sub _) (h.d A _).ge

theorem hn_gt (t : ℝ) : (m.bundle A).hn.gt t = m.g.sub (A.hn.gt t) :=
  Degree.match_gt (h.profit A) (m.rk_g_sub _) (h.d A _).ge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong
