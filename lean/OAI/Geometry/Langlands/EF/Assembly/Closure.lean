module

public import OAI.Geometry.Langlands.EF.Assembly.API
import OAI.Geometry.Langlands.EF.Assembly.Assemble
import OAI.Geometry.Langlands.EF.Assembly.Slot.Closure
import OAI.Geometry.Langlands.EF.Assembly.Outer.Closure
import OAI.Geometry.Langlands.EF.Assembly.Forecasts
import OAI.Geometry.Langlands.EF.Assembly.Issue
import OAI.Geometry.Langlands.EF.Assembly.Placement

/-!
# Assembly closure
-/

public section

namespace OAI.Geometry.Langlands.EF.Assembly

theorem claim : Claim := by
  exact claim_of Slot.claim Outer.claim dispatch placement forecasts

end OAI.Geometry.Langlands.EF.Assembly
