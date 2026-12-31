module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Gears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Teapot

/-!
# Geometry for the contact tests of the wall

See `Contacts`. Here we use the aperture readout from `Teapot`.
Both the readout and the sleeves use the same address construction.
We ask about answers and contacts over an ensemble, and about
some estimates working in just a single year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

open Zinc Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]

/-- In a trench near the pole, one wall aperture wins over
the other. -/
def markWins [Zoom] (c : Coupon) : Prop :=
  ∀ ⦃q w⦄, Due c q (Copy.token w) →
    u q.x.2 ≤ 0.39 → |c.y.hall.R q.x.2 - 0.116| ≤ ep →
      (c.y.hall.R q.x.2 ≤ 0.116 → w = .plus) ∧
      (0.116 + 0.1*ep ≤ c.y.hall.R q.x.2 → w = .minus)

variable [Aperture] [Vista] [Bell] [Rider] [Factory] [AddressBook]

class Armor : Prop where
  dial [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Dial Cup.angle s.b
  picks [Zoom] (c : Coupon) : Picks Cup.angle c

class Jacket : Prop where
  register [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Register Cup.angle e.coupon
  wins [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → markWins e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
