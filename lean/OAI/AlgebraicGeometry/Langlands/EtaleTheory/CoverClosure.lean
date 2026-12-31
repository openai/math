module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.NormalAPI

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveClosure
import OAI.NumberTheory.Langlands.AG.GeometrySpreadClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FieldCompact
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.LynFactsClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperFinite

/-! # Cover compactification, modulo finite normalization of schemes -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

public theorem coverCompactAPI [AG.FiniteNormalizationAPI ℤ] : CoverCompactAPI := by
  have := AG.properFiniteAPI (k := ℤ)
  have := AG.ampleAPI
  have := AG.embeddingAPI
  have := AG.Grass.api
  have := AG.lynFacts
  have := AG.affineSpreadLaw
  have := AG.spreadProper
  have := curveAPI
  exact fieldCompact.api

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
