module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier

/-!
# Light and blur: slot obligations

For each layer contributing relay reach:

* Layout of lit positions and reach. (Here tested on a somewhat
  larger region as in sleeve geometry; see also `Zinc.Located`.)
* Stability of reach under a small blur of position and spectator.
  When testing the next year, only need this stability away from
  a thin collar of its own.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo D.Geo DSL

open Zinc
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Iron] [Bell]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

def lit (g : Coupon) (d : Bool) (X : Token) (x : Pin) : Prop :=
  (Iron.get g X).flag d x ∨ -11 ≤ value g X d false x

structure Dock (g : Coupon) (d : Bool) (X : Token) : Prop where
  layout {x} : lit g d X x →
    ∀ i : ℤ, i = 0 ∨ i = 1 → Sites (g.day d) X.rank x.2 (Calendar.slip i).dial
  blur {x x' : Pin} : g.pair →
    x' ∈ disc (g.y.slip.x * c 100) x →
    (d = true → Shoal g.z x.2 ∧ Shoal g.z x'.2) →
    ∀ ⦃a⦄, a ∈ rates →
      AtLeast (value g X d false x) a → AtLeast (value g X d false x') a

end

variable [Aperture] [Vista] [Rider]

abbrev Docks (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble},
    p.OK → e.OK p →
      ∀ d (X : Token), X.Valid → X.role = r → Dock e.coupon d X

class RimPort : Prop where
  docks : Docks .rim

class FlyPort : Prop where
  docks : Docks .fly

class ArcPort : Prop where
  docks : Docks .arc

class BridgePort : Prop where
  docks : Docks .bridge

class MatePort : Prop where
  docks : Docks .mate

class WallPort : Prop where
  docks : Docks .wall

class PolePort : Prop where
  docks : Docks .pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf
