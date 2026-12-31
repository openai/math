module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Private-apparatus engine interface

The geometry here is for layer C, the (first continuing) chord layer
of the private disks, cf. ADS `tprivate`. There are finitely many pens,
with broad footprints and no optical tiling within a pen. The geometry
is made for the whole year; similarly for the next year, even if the
equations solved for at this stage are on a cropped region. Below, first
we give the generation parameters (`Print`). Given a nominal metric, the
engine returns the staves. We also give the Doppler cutoff band sizes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-- Proposal for a sufficiently small standard aperture, from the torus
construction. -/
class AirGuard [Request] [Design] [Forecast] [Block] where
  upper : ℝ
  pos : 0 < upper

class AirGuard.Ok [Request] [Design] [Forecast] [Block] [AirGuard] [Aperture] : Prop where
  lt : Aperture.eta < AirGuard.upper

namespace Disk

variable [Request] [Design] [Forecast]

structure Print where
  world : UIdx
  hall : Hall ℝ
  venue : Cloth ℝ
  al : Almanac ℝ

/-- C pens; given a nominal metric, construct the stave for each pen, and
the band size for the Doppler cutoff (scalar per pen suffices here).
Geometry over the zoom scalars for propagation; also real renderers. -/
class Engine [Block] where
  cells : Finset Year.Cell
  stave : Print → Cloth ℝ → Year.Cell → Stave ℝ
  staveK [Zoom] : Hy Print → Cloth K → Year.Cell → Stave K
  band : Print → Cloth ℝ → Year.Cell → ℝ
  bandK [Zoom] : Hy Print → Cloth K → Year.Cell → K

end Disk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
