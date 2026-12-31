module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Curvature of compactified and physical backgrounds

Explicit curvature and metric regularity for empty anti-de Sitter,
in both model conventions (disk/tube and doubled cylinder).
Also the reflecting-wall condition on this background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ContDiff

/-- Disk physical background, including also the negative side when z is negative. -/
def bgAdS (p : V 4) : Mat 4 4 := (defZ p ^ 2)⁻¹ • bg p

/-- Keep just the spatial part of the background by adding dt². -/
def eraseTime (g : Mat 4 4) : Mat 4 4 := g + Matrix.single 0 0 1

open ESU

class GeoCurveTheory : Prop where
  good_bg : (Rep.wall bg).Good ∞ tube
  weyl_wall_bg (p : V 4) : (flat 4).weyl (Rep.wall bg).h.mat p = 0

  bg_metric (p) : Coord.IsMetricAt ∞ bg p
  bg_ricci (p) : Coord.ricci bg p = (2 : ℝ) • eraseTime (bg p)
  bg_scalar (p) : Coord.scalar bg p = 6
  bg_weyl (p) : Coord.weyl bg p = 0
  bg_hessian (p) : Coord.hessian bg defZ p = -defZ p • eraseTime (bg p)

  bgAdS_metric (p) (hz : defZ p ≠ 0) : Coord.IsMetricAt ∞ bgAdS p
  bgAdS_ricci (p) (hz : defZ p ≠ 0) : Coord.ricci bgAdS p = (-3 : ℝ) • bgAdS p
  bgAdS_scalar (p) (hz : defZ p ≠ 0) : Coord.scalar bgAdS p = -12
  bgAdS_weyl (p) (hz : defZ p ≠ 0) : Coord.weyl bgAdS p = 0
  bgAdS_riemann (p) (hz : defZ p ≠ 0) :
    Coord.riemann bgAdS p = (-1/2 : ℝ) • kulkarni (bgAdS p) (bgAdS p)

  compact_metricAt (p) : ESU.IsMetricAt ∞ compact p
  compact_ricci (p) : ESU.ricci compact p = (2 : ℝ) • eraseTime (compact p)
  compact_scalar (p) : ESU.scalar compact p = 6
  compact_weyl (p) : ESU.weyl compact p = 0

  vacuum_metric (p) (hz : z p ≠ 0) : ESU.IsMetricAt ∞ vacuum p
  vacuum_ricci (p) (hz : z p ≠ 0) : ESU.ricci vacuum p = (-3 : ℝ) • vacuum p
  vacuum_scalar (p) (hz : z p ≠ 0) : ESU.scalar vacuum p = -12
  vacuum_weyl (p) (hz : z p ≠ 0) : ESU.weyl vacuum p = 0
  vacuum_riemann (p) (hz : z p ≠ 0) :
    ESU.riemann vacuum p = (-1/2 : ℝ) • kulkarni (vacuum p) (vacuum p)

export GeoCurveTheory (good_bg)

namespace ESU
export GeoCurveTheory
  (compact_metricAt compact_ricci compact_scalar compact_weyl
   vacuum_metric vacuum_ricci vacuum_scalar vacuum_weyl vacuum_riemann)
end ESU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
