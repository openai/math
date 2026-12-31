module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar

/-!
# Glider connectors: stage financing

Supporting contract for `Glide.Cellar`:

* permanent and snapshot environments fit for flying and
  showing;
* paying depth resolution even at the crop cutoffs;
* sleeve computation and rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo T.Glide

variable [Request] [Design] [Forecast]

/-- Builders for sleeves of the piece. -/
class Fabric [Request] [Design] [Forecast] [Block] where
  real : Print → Ledger ℝ → ℕ → Sleeve ℝ
  zoom [Zoom] : Hy Print → Ledger K → ℕ → Sleeve K

/-- Actually installed. -/
class Laced [Block] [Fabric] [Show] : Prop where
  real : Show.piece.sleeveRaw = Fabric.real
  zoom [Zoom] : Show.piece.sleeveK = Fabric.zoom

variable [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

def pCut [Zoom] (dw : ℝ) (y : Slip) : Crop → ℝ
  | .full => y.dialPrices.a
  | .lite => y.dialPrices.W
  | .lower => dw * s 630

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Depth scales and budgets. -/
structure Depths (u : Stagebill) : Prop where
  W : 10000 * u.b.slip.dialPrices.W < u.b.slip.dialPrices.a
  bound {k t} : Roomy t u.i u.b.slip u.w k Role.fly.rank →
    10^95 * (pCut Calendar.dw u.b.slip k + Calendar.dw * s 650 + u.w +
      u.b.slip.dialPrices.Δ) < t.charge
  cutoff (k) :
    let c := Wheel.cutoff u.b.hall u.b.slip.dial k
    0 < c ∧ c ≤ tip u.b.hall / 1000 ∧
      0 ≤ pCut Calendar.dw u.b.slip k ∧
      ExactPrice (pCut Calendar.dw u.b.slip k) c

/-- Paying for stations and film. -/
structure Reserves (p : Province) : Prop where
  flight : Station p.hall Calendar.dw FlightTheory.threshold
  camera : Station p.hall Calendar.dw Cinema.threshold
  film {u} : Stagebill.OK u p → Filmstock u
  seating {u} : Stagebill.OK u p → Seating u.b
  depths {u} : Stagebill.OK u p → Depths u

end

class Chest : Prop where
  reserves [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → Reserves p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
