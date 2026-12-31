module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Install

/-!
# The direct kernel

KWF (kernel wavefront) produces a suitable kernel before controller
design, and permits using that kernel after design to analyze pulses.

Hi2, Hk, Xn2; [V] I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF

set_option autoImplicit false

@[expose] public section

open Control

class API [Tracks] [Stage] : Prop where
  kernel {e : Cal.Env} {n : ℕ} {b : Scope e n} :
    b.OK → ZoneOK e.farm b.shell b.O → Floor b.shell b.O →
    ∃ k, Sound b.shell b.O b.η b.responses k ∧ PulseAPI b b.responses k

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF
