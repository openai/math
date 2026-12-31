module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlStageFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Lamp

/-!
# Interior seeds

Prescription at the overlap of each zoom diamond with the exterior.
The seed will be the only prescribed leading beam there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

set_option autoImplicit false

@[expose] public section

noncomputable section

open Control

def lamp (s : Site) (i : UnitID) : Through.Lamp where
  width := s.width i
  zeta := s.way.ζ i
  amp := s.amplitude i
  color := i.sib

def seed (s : Site) (d : Bool → ℝ) (i : UnitID) :=
  (s.lamp i).seed (s.inlet i) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site
