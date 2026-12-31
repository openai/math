module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway

/-!
# Two polar sleeve checks

We record separately two uses for our polar acquisition sleeve:

* The sweep panel glimpse guarantees and recognition of the
  exposed depth constraints for pose motions.
* The radial depth coordinate at the opening polar pier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo Wallet Zinc Wax
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll]
variable [Aperture] [Vista] [Bell] [Rider]

class Deep [Survey] : Prop where
  depth [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s' : Stagebill} :
    p.OK → s'.OK p → Birth p s'.b → (pier s'.b).DepthOK (s 301)

variable [Peaks] [Yard] [Iron]

/-- Sweep payments for a polar kit.

Along with the glimpse checks for all polar slots, we inspect
poses on active labels for the exposed seals for this layer.
On those arms we can decode the depth/retreat prescription even
at nearby pins. -/
structure IrisBill [Zoom] (m : Coupon) (μ : K) : Prop where
  polish {X : Token} : X.role = .pole → X.Valid → Polished m μ X
  formula (i : Seal) (d b : Bool) (v : K) (c : V4 K) :
    i.earned m μ → (i = .upper ∨ i = .lower) →
    let k := kit (m.day d) b v
    let x : Pin := (v, k.fan.guide.Z (k.coord c))
    let f := reply m (token .pole color b) (i.query x)
    let sign : K := if i = .upper then 1 else -1
    k.deep 42 c → |c 2| ≤ 0.422 → Kit.reach c ≤ 0.665^2 → i.charge m x →
      0.41 ≤ sign * c 1 ∧
      ∀ y, (i.grid m μ).near x y →
        let g := kit (m.day d) b y.1
        let z := g.fan.decode (g.fan.bay.cap gloss y.2) 1
        sign * z ∈ Set.Icc 0.41 0.59 ∧
        f.D d y = g.fan.bay.h * (0.5 - sign * z) ∧
        f.E d y = if i = .upper then g.year.width.narrow else g.year.width.pole

class Iris : Prop where
  frame [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → IrisBill e.coupon Calendar.slow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
