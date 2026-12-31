module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Eligible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gain

/-! # Eligibility finances a catalog in single-field existence -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

/-- In an underwritten runway with all parcels eligible,
we may additionally obtain a spanning place. -/
class LoanAPI [LMS.CompletionTheory.{0}] : Prop where
  gain : ∀ {E : Type} [PseudoMetricSpace E] [SMul ℝ E] {r : Runway E} {pool : Set E}
      {g : Price E (AlgClosure ℚ)} (c : Catalog),
    Underwritten r pool g → (∀ i, Eligible r pool g (c.parcel i)) → FieldGain c.Open

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
