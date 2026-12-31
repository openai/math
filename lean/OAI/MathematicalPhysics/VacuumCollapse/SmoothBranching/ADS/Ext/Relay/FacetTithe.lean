module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Meridian dossiers

See ADS `rgeo`. In each ensemble, seals and ruling protections; at
birth more around a pier. Definitions in `Coin`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Stage Wallet

variable [Request] [Design] [Forecast] [Block]

/-- Stationary-era opening. We don't require venue agreement on the
whole annulus. -/
structure Wallet.Birth [Zoom] (p : Province) (b : Brochure) : Prop where
  age : b.slip.age = 0
  nom (v) : b.nom v = b.nom 0
  graze (v) : (b.ledger v).graze = .blank
  venue (x) : (0.03 ≤ p.hall.R x ∨ (1 : K) ≤ |x 3|) → b.nom 0 x = p.venue x

class Meridian [Grain] [Peaks] [Aperture] [Vista] [Bell] [Rider]
    [Press] [Loom] [Facia] [Keel] : Prop where
  sealed [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Sealed e.coupon
  pier [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Birth p s.b → PierSafe s.b (Keel.pier s.b)
  cells (crop) : Press.cells crop = Press.cells .full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
