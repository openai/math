module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Admissible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Regular
public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI

/-!
# Full directed price system

For measurements:D:prices and measurements:D:rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open CategoryTheory.Langlands

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith} [Compatible R] [SlopeTensor R]

/-- Directed arithmetic pricing with its toolkit.

* `prices` (all simultaneous, for each given multiplier): `Law`, `Calibration`
  and `Librarian` **for the same systems**.
* See Price.Law, Price.BookLaw, System.Core for core price properties.
* See also Clips (literal array/tensor operations and joint shifts)
  and Stair (dominance and product formula with shifts).
* The other fields cover port classes and arithmetic tools for the above. -/
structure Schedule (W : Set R.Place) [∀ v : W, v.val.Central] (N : Type) : Prop where
  prices : HasLibrarian W N
  covers {x : R.Bundle} {F : Badge x} : Admissible F → Modelable W F
  hues {x : R.Bundle} : x.BoundedSlopes → ∀ c, Modelable W (hue x c)
  suitable : ∃ v, Suitable W v
  sing : SingAPI R.G
  loc : LocalSingAPI R
  product : ProductHN R
  slide : SlideHN R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
