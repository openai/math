module

public import OAI.NumberTheory.Langlands.ED.PriceAPI
public import OAI.NumberTheory.Langlands.ED.Ext
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price

/-! Pricing hypotheses for the frame bridge -/

public section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections

variable [Division] {d : Type} [Fintype d] {S : Type} [MeasurableSpace S]
    {R : Arith} {s : Scalar R} {A : Diagram d R.B}

theorem endAtZero_iff : A.EndAtZero ↔ A.Determined :=
  Iff.rfl

theorem Paints.priced [PencilExtension.{0}] [R.Coherent]
    {m : A.EMeter S} (pm : A.Paints m)
    (ha : s.Family Set.univ A) {E : Set S} (he : MeasurableSet E) :
    A.Priced m E :=
  ⟨(pm.slice_base he).trans (measure_eq ..), pm.price_diag ha he⟩

end OAI.NumberTheory.Langlands.ED.Diagram
