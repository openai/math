module

public import OAI.AlgebraicGeometry.Langlands.CFF.AGAPI

import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.AlgebraicGeometry.Langlands.CFF.PQP

/-! # Closure for function-field points -/

namespace OAI.AlgebraicGeometry.Langlands.CFF

open NumberTheory.Langlands



public theorem pqpNetAPI : PQPNetAPI := by
  constructor
  intro k _ _ X
  have := AG.chartedAPI k
  exact pqpNetFacts

end OAI.AlgebraicGeometry.Langlands.CFF
