module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP

/-!
# Marked crossing data

Schedule ray family accessor for marked full crossings, before the
choice of annual trials. See Ci, Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section

open Ultra

/-- Bow for a trial on a given span at a given source echo (for
integral slips). -/
class Rain where
  bow : Hy (Trial → Span → ℤ → Pass.Bow)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
