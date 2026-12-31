module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensFocus

/-!
# Planner for an impulse: types

For each bend (address `Kit.Lens`) we want to build a tube with
annular incoming, such that the fields will realize desired lensing.
ELens.1–5.

* Here, types `Bid` (design and other inputs) and `Planner` (outputs).
* `Planner` module: `Kit.Lens.plan`, `impress` (operations on a trial
  host and bid).
* `Contract`: main result interface (`Plannable` holds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ribbon ER

@[expose] section

/-- Incident wire pose (position and spatial covector), frame,
null rotation parameter, kick coefficients (indexing from degree 1).
Keep as inputs that can be interpolated. See `icon` for the
desired design. -/
abbrev Icon [Epoch] := Ray.Phase 3 × Mat 4 × X 2 × (Fin txJ → ℂ)

/-- Design, transverse tail label, gauge lift (gauge
coefficient per unit TT). -/
abbrev Bid [Epoch] := Icon × X 2 × Four ℂ

/-- The icon of a leg with incident pose independent (e.g., trace
to incidence with a trial host, but use the idealized frame and kick). -/
def icon [Epoch] (l : Leg) (inc : Ray.Phase 3) : Icon :=
  (inc, l.F, l.turn, fun j => l.kick (j.val + 1))

/-- Recipe to build the tube and its incoming; accessories such as
guide affine frequency (`focus`). `n` counts higher annular modes. -/
structure Blueprint (n : ℕ) where
  seed : Seed
  ann : Ann n
  focus : Lens.Focus

/-- Output type with the high calibration length for annular modes. -/
abbrev Planner [Epoch] := Blueprint Lens.modes

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
