module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Entrance condition to disk palette validity

The private-sector C closures of ADS `tprivate` use static, untiled
disk staves. In particular they work even for widths that would
interfere with a tiling, or with drift estimates on a long launch
sequence. We separate their check into two interfaces:

* abstract validity, score and kit, given compact availability of
  the static construction;
* for realizing the abstract scene as an actual year portfolio,
  a low entrance condition: proper year/format, nomination wide
  enough in relation to a toll. No control of exact agreement with
  raw geometry is needed here (that will come into play later,
  when checking the scene for the wage gates).

This file gives the latter condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo

variable [Request] [Design] [Forecast]

/-- Coverage of nomination and scene scales by a palette toll. -/
def Covers (a Y : Year) (w : ℝ) (t : Toll) : Prop :=
  0 ≤ w ∧ (∃ u, t.Valid a u ∨ t.Valid Y u) ∧
  1e500 * (w + a.x * c 69) ≤ t.charge ∧ t.charge ≤ Y.charge

variable [Block] [Aperture] [Vista] [Bell]
  [Glide.Early] [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Entrance condition. -/
structure Quay (b : Brochure) (t : Toll) : Prop where
  lane : Scenario.lane ≠ .main
  ticket : b.toTicket = nowTicket ∨ b.toTicket = nextTicket
  nom : ∃ w, Covers nowTicket.slip.year b.slip.year w t ∧
    Taut w Scenario.hall Scenario.venue b.nom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
