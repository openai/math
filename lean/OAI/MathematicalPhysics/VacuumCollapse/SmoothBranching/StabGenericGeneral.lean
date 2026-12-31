module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace

/-!
# General position at the generic station

Connector and cluster tests of Ce.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

def Generic.Scene.NoCenter (d : Generic.Scene) : Prop :=
  ∀ {t q z I x}, d.Incidence t q z I x → ∀ i ∈ I, (x i).wing ≠ 0

namespace Stab

open Ultra

def optics (c : Cmd) (s : Cal.Site) : Generic.Scene where
  c := c.job.c
  p := s.program
  g := s.i
  H := s.shell.sheet
  P := s.P
  cell n := (c.kit.setting n).cell s.i
  offset n b := c.knobs (.offset n b)

class General [Bench] [Venue] [Display] [Stock] : Prop where
  optics : Ev (let d := optics (Display.cmd generic) (Venue.site generic); d.Clear ∧ d.NoCenter)

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
