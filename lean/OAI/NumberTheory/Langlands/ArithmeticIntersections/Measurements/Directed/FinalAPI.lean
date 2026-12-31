module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.SeparatingFlags

/-!
# Input for arithmetic directed prices

The slope-color and
small-leg-style prices, as needed in the proofs here.

`SlopeTensor R` is a separate arithmetic-category kit
(expected theorem in the setting here, not an additional substantive
hypothesis once kit proofs close).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

/-- Arithmetic input for directed prices. Use also with centrality at each place of W. -/
structure PriceInput {R : Arith} [Full R] (W : Set R.Place) : Prop where
  coprime : W.Pairwise (fun v w => v.Coprime w)
  many : ∃ x : ℕ → R.Place, Pairwise (fun i j => (x i).Coprime (x j))
  ribbon : ∃ J : Ribbon R.B, J.Valid
  separation : ∃ _ : LengthComplete R.N, Separating R.N

class PricesAPI : Prop where
  prices : ∀ {R : Arith} [Full R] [SlopeTensor R]
    {W : Set R.Place} [∀ v : W, v.val.Central],
    PriceInput W → ∀ (N : Type) [Finite N] [Nontrivial N], HasPrices W N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
