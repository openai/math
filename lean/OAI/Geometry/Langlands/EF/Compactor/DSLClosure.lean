module

public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.Compactor.Pairer.Compact
import OAI.Geometry.Langlands.EF.BV.Arithmetic

/-! # Closure for unordered compacting tensor -/

public section

namespace OAI.Geometry.Langlands.EF.Compactor

@[instance] theorem api : API := by
  exact Pairer.compactor ⟨BV.tc_add,BV.tc_ult⟩

end OAI.Geometry.Langlands.EF.Compactor
