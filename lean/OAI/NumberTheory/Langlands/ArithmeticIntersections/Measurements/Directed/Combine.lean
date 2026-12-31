module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ExtractionAPI.Extraction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Consequences
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Make
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch

/-! # Combining junctions, kernel and deck extraction -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open CategoryTheory.Langlands
open Arith Pricing

theorem prices_of_components [KernelAPI] [Tensor.WidthAPI]
    (dj : Junction.DuelTheorem) (ex : ExtractionAPI) {R : Arith}
    [Full R] [SlopeTensor R] [BandAPI R] [SingAPI R.G] [LocalSingAPI R]
    {W : Set R.Place} [∀ v : W, v.val.Central] (hi : PriceInput W)
    (N : Type) [Finite N] [Nontrivial N] : HasPrices W N := by
  have : Comp.BatchAPI :=
    { runs := fun _ _ _ _ h => Runs.batch h
      structural := fun A s => A.structuralIso_batch s }
  obtain ⟨x, -⟩ := hi.many
  have hd : DuelsReady W := {
    gen := by
      intro I t o law h
      exact dj R (x 0) _ _ _ _ (Junction.genScroll_source W o h) law
    loc := by
      intro v I t o law h
      exact dj R (x 0) _ _ _ _ (Junction.locScroll_source v.val o h) law
  }
  obtain ⟨_, hp, hc⟩ := makePrices hd (ex hi N)
  exact hc.hasPrices hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
