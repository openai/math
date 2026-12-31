module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
public import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-! Which tasks are priced by directed prices. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

/-- Conditions for pricing. `good` will be bounded slopes. -/
structure Allowed (good : C → Prop) (A B : Ports C) {S L : Type}
    (F : Format S L) (s : L → ℝ) (f : L → Mor A.obj B.obj) : Prop where
  source : A.Good good
  target : B.Good good
  scores : F.LocalSum s
  runs : ∀ l, Runs A B (f l)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
