module

public import OAI.NumberTheory.Langlands.EulerData.VerticalAPI

import OAI.NumberTheory.Langlands.OrderGrowth
import OAI.Analysis.Langlands.HadamardClosure

/-!
# Vertical growth theorem
-/

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

public theorem verticalTheorem : VerticalTheorem :=
  @verticalTheorem_of_hadamard hadamard

end OAI.NumberTheory.Langlands.EulerData
