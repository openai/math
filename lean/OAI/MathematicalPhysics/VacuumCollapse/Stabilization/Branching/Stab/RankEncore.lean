module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Repeat
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Repetition invariance of playability

Calibration in the stable construction (Xm/Xo): after obtaining full control
and nondegeneracy one can realize repeated periods, with corresponding
rank conditions; one can also change the controls over the same station or
retune the damping arrangement.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab
open Cal

class EncoreAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  /-- Repeat and use any key mounted at the new period. -/
  rep {e : Env} {laser : Bool} {s : Console e.θ} {n : ℕ} (hl : Latch e laser s)
    (hn : 0 < n) (hd : Decking e laser (s.toShow.rep n)) {c : Cmd}
    (hk : Keyed e (s.site.rep n) c) :
    (s.toShow.rep n).Playable c
  /-- Keep the period; change the key. -/
  rekey {e : Env} {laser : Bool} {s : Console e.θ} (hl : Latch e laser s) {c : Cmd}
    (hk : Keyed e s.site c) :
    s.Playable c
  /-- Retune; keep the key. -/
  retune {e : Env} {laser : Bool} {s : Console e.θ} (hl : Latch e laser s) (d : He.Damp)
    (hd : Decking e laser (s.toShow.retune d)) :
    (s.toShow.retune d).Playable s.cmd

namespace Latch

export EncoreAPI (rep rekey retune)
end Latch

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
