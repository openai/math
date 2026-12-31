module

public import OAI.Geometry.Langlands.EF.Assembly.Slot
import OAI.Geometry.Langlands.EF.Assembly.Slot.Press
import OAI.Geometry.Langlands.EF.Assembly.Slot.Bulk.BulkProof
import OAI.Geometry.Langlands.EF.Assembly.Slot.Send

/-!
# The slot tensor
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

public theorem claim : Claim := by
  exact claim_of localClaim Bulk.claim plan

end OAI.Geometry.Langlands.EF.Assembly.Slot
