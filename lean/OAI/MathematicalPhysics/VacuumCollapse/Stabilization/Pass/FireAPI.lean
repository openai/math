module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-! # Firewall through the reverse pass -/

set_option autoImplicit false

@[expose] public section

open Stabilization.Branching
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab

class FireAPI [SiteCore] [SiteData] : Prop where
  fireproof {f e} : Partner f e → Fireproof e

namespace Partner

export FireAPI (fireproof)
end Partner

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
