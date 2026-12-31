module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn

/-! Consequences for total zero. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory

variable {R : Arith} [TotalOnKit R] (v : R.Place)

theorem total_zero_iff (X) [IsTorsion X] :
    v.total X = 0 ↔ ∀ e : v.Eval, e.Done X 0 := by
  have hl (e : v.Eval) : e.Done X 0 ↔ e.loss X = 0 := by
    rw [Eval.Done, e.trace_of_nonpos _ le_rfl, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
  rw [← v.totalOn_univ]
  simp only [hl]
  constructor
  · intro ht e
    have hh := v.lintegral_loss Set.univ X
    rw [ht, ENNReal.ofReal_zero, Measure.restrict_univ, mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr v.weight_pos).ne',
      lintegral_eq_zero_iff (v.lowerSemicontinuous_loss X).measurable] at hh
    have hd : Dense {e : v.Eval | e.loss X = 0} := Measure.dense_of_ae hh
    have hc : IsClosed {e : v.Eval | e.loss X = 0} := by
      simp only [← nonpos_iff_eq_zero]
      exact (v.lowerSemicontinuous_loss X).isClosed_preimage 0
    have hp := hd e
    rw [hc.closure_eq] at hp
    exact hp
  · intro h
    simp [totalOn, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
