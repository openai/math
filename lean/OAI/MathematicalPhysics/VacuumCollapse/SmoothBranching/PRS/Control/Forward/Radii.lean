module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlForwardRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Geometry

/-!
# Radius properties

Comparison in core charts; a lower bound on lanes elsewhere;
and meeting the geometry requirements for Morawetz estimates.
See PRS III.G1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

@[expose] public section

open Ultra Stab.Port Stab.Laser.Ray Stab.Laser.Focus

class Radii : Prop where
  box (l : Loc) (h : l.Climate) (b : Bool) (i : Hy UnitID) (z : Hy X) :
    Ev (l.site.has i ∧ b = i.origin ∧ ‖z‖ ≤ Way.L / 4) →
    l.radius b (l.site.way.chart i z) ≐[Budget.level 1] rr l.scale.K z
  lane (l : Loc) (h : l.Climate) (b : Bool) (i : Hy UnitID) (p : Hy Label) (x : Hy X) :
    Ev (l.site.way.On b i p x) →
    1 ≲[Budget.level 1] l.radius b x ∨
      ∃ z : Hy X, Ev (x = l.site.way.chart i z ∧ b = i.origin ∧ ‖z‖ < Way.L / 1000)
  ok (w : Theater) (h : w.Online) : w.desk.WeightOK w.radius
  cuff (w : Theater) (h : w.Online) : House.Brick.Cuff w.box w.radius

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
