module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-! A sample satisfying the horizon law and place conditions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R}

/-- Sample validity: places, measurability and motion law. -/
structure Sample.Valid (s : Sample P G) (m : ℝ) : Prop extends s.IsHorizon m where
  places : P.ValidOn s.uses

namespace PrimeMotion

lemma Valid.sample {a : PrimeMotion P G} (h : a.Valid) (h' : a.Horizon) :
    a.sample.Valid 1 where
  toIsHorizon := h'.isHorizon h.measurable
  places := by rw [sample_uses]; exact h.places

end PrimeMotion

end OAI.NumberTheory.Langlands.ArithmeticIntersections
