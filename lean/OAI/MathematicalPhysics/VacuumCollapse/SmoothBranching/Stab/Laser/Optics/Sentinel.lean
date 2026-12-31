module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Threat

/-! Additional clearance for dual propagation. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false

@[expose] public section

open Port.Control Port.Control.Base

/-- The green web also contains the sink trajectory, and all bridge
trajectories. -/
class Sentinel [Requested] [Base] [Threats] : Prop where
  sink {e} : Requested.valid e → ∀ t,
    tx t ((show0 e).site.shell.sheet.phase t ((show0 e).site.shell.sink t)).1
      ∈ (Threats.threat e).green
  bridges {e} : Requested.valid e → ∀ n ∈ e.circuit.nodes, ∀ t,
    tx t (Bichar.pRay (show0 e).site.i 0 ((show0 e).site.program.bridge n) t).1
      ∈ (Threats.threat e).green

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
