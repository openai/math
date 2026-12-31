module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveGeneration
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.LynFactsClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.AG.ProperFinite

/-! # Closure of the curve geometry API -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

public theorem curveAPI : CurveAPI := by
  have := AG.properFiniteAPI (k := ℤ)
  have := AG.ampleAPI
  have := AG.Grass.api
  have := AG.lynFacts
  have := AG.cartierAPI
  exact curveAPI_of_order (curveOrder curveGeneration)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
