module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core

/-!
# Annular tails: wires

Small interface for consuming the outputs of the gluing work at
the low-depth end of the annulus, and for coupling a piece of the
checkpoint reconstruction. See also the other compact step wires.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Stage

/-- Real decoding rule for a piece of the metric, for special use
towards the low-depth end of the annulus. -/
class Awning [Request] [Design] [Forecast] [Block] where
  read : Input → Bus → Cloth ℝ

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- Sleeve: Incoming metric to use at low depth (after the first step).
Reconstructed with particular guarantees about its widths. -/
class ArcticSleeve where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cloth K

/-- Start-up metric and plate with low-depth reach. Only used
in first step. -/
class PBFeeds where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K

/-- Proposal for the low-depth part of renewal.
`heat` is an increment to the Hamiltonian H. -/
class CapeHands where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K
  heat [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate.Fn K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
