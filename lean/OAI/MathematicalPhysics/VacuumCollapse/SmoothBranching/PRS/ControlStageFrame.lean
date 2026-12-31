module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Lobby

/-!
# Venue for playing WKB games

Nonlinear histories: require the interior player at all home slots.
For a linear pinned job, the set of slots in use will be restricted
to those in one chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Stab.Laser.Polar.Reef Control.Games

/-- Zoom patch at one event. -/
def Site.inlet (s : Site) (i : UnitID) : Inlet :=
  s.way.inlet i (s.way.zoomParam s.T i)

/-- Players at a site. -/
def Site.board (s : Site) : Board UnitID where
  uses := s.home
  inlet := s.inlet

def Loc.venue (l : Loc) : Venue UnitID where
  board := l.site.board
  «ω» := l.scale
  L := Way.L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
