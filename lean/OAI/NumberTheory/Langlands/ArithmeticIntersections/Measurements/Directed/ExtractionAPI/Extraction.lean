module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.FinalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Conditions

/-! # Extraction target -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

def ExtractionAPI : Prop :=
  ∀ {R : Arith} [Full R] [SlopeTensor R] [BandAPI R]
    {W : Set R.Place} [∀ v : W, v.val.Central],
    PriceInput W → ∀ (N : Type) [Finite N] [Nontrivial N], DeckReady W N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
