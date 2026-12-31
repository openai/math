module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI

/-! # Concentration passes along passages -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable {I : Type} {U : UFrame I} {R S : Arith} [R.Coherent]
variable {A : I → R.Bundle} {B : S.Bundle} {x : ℝ}
variable {p : Passage U (fun _ => R) S}

/-- Peaked implies UI. -/
theorem Peaks.ui (h : Peaks U.f A (fun _ => x)) : UI (R := fun _ => R) U A :=
  ui_iff_deviation.mpr
    ⟨⟨2,h.rank.eventually (ge_mem_nhds (by norm_num))⟩,
     fun _ e => ⟨x,h.dPlus.eventually (ge_mem_nhds e)⟩,
     fun _ e => ⟨x,h.dNeg.eventually (ge_mem_nhds e)⟩⟩

variable [S.Coherent]

/-- Concentration along a bridge iff the limit is firm. -/
theorem Bridge.peaks_iff (b : Bridge p A B) :
    Peaks U.f A (fun _ => x) ↔ B.Firm x := by
  have r := b.tendsto_rank
  have d := b.tendsto_dAbs (tendsto_const_nhds (x := x))
  constructor
  · intro h
    exact ⟨tendsto_nhds_unique r h.rank, tendsto_nhds_unique d h.dAbs⟩
  · intro h
    rw [h.rank] at r
    rw [h.dAbs] at d
    exact ⟨r,d⟩

theorem Peaks.firm (h : Peaks U.f A (fun _ => x)) (b : Bridge p A B) : B.Firm x :=
  b.peaks_iff.mp h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
