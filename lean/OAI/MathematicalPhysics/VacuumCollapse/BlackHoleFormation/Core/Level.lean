module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input

/-!
# Horizon level for unpinned stations

There is an intrinsic edge (with strict bunching) through which we have
vacuum, with clearance. In addition to the gauge compatibility and radial
conditions of `EBase`, here are the facts we keep about this level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

public section
open SmoothBranching

open Set SmoothBranching.BaseStation SmoothBranching.ECore SmoothBranching.World
open scoped Matrix.Norms.Elementwise

class Level [Target] [BaseStation] [BiGauge] [ECore] : Prop where
  setup : Geometry.Setup e 0.114 0.202
  radial : ∀ r ∈ Icc 0.114 0.14 ∪ Icc 0.182 0.202, Geometry.Radial e r
  strict : Geometry.StrictEdge e rim stop (Merger.reserve Target.r)
  edge : Γ = (Geometry.edge e rim stop).extGraph
  bounds : ∀ t x, rad x = 1 → Γ.r (t,x) ∈ Ioo 0.14 0.18
  small : clearance ≤ 0.0001
  quiet : ∃ w : ℝ, 0 < w ∧ ∀ p, rim - w < rad (sp p) → Γ.gap p < 3 * clearance →
    PDE.Ein.C BiGauge.e ge p = 0 ∧ Coord.ricci ge p = 0
  overlap (p : V 4) : rad (sp p) ∈ Icc 0.123 0.14 → Merger.overlap i p = e p
  cd : ContDiff ℝ (Merger.reserve Target.r) i

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
