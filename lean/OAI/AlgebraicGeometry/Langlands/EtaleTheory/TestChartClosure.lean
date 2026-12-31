module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChartProof
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperFinite

/-! # Closure of the test chart API -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

public theorem testChartAPI : TestChartAPI :=
  @testChartProof AG.properFiniteAPI AG.Grass.api

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
