module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session

/-!
# Masks up the opening chambers

Using some of the same geometry as the last opening band
(ADS `rattach`), furnish smooth masks for use in the elliptic solves,
covering

* a polar-cap chamber together with the region above the screen
  (with a margin),
* a slightly narrower polar-cap chamber alone.

Also some estimates for checking clearance at the slide rate.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open AxK

section

variable [Request] [Design] [Block]

namespace Band

/-- Cover the polar caps or the screen. -/
structure Mantel (b : Band) (f : KV 4 → K) : Prop extends
    Station.Mask (s 401) ∅ f where
  support (x) : f x ≠ 0 → |srad x - 3| < 0.387 ∧
    (b.u x ≤ 0.630^2 ∨ -mon (s 264) ≤ b.z x)
  one (x) : |srad x - 3| ≤ 0.3851 →
    (b.u x ≤ 0.626^2 ∨ -0.5 * mon (s 264) ≤ b.z x) →
    f x = 1

/-- Cover narrower polar caps. -/
structure Hood (b : Band) (f : KV 4 → K) : Prop extends
    Station.Mask (s 401) ∅ f where
  support (x) : f x ≠ 0 → |srad x - 3| < 0.387 ∧ b.u x ≤ 0.620^2
  one (x) : |srad x - 3| ≤ 0.3851 → b.u x ≤ 0.616^2 → f x = 1

end Band

end

class MantelTheory : Prop where
  mantel : ∀ [Request] [Design] [Block] {b : Band}, b.OK → ∃ f, b.Mantel f
  hood : ∀ [Request] [Design] [Block] {b : Band}, b.OK → ∃ f, b.Hood f
  z : ∀ [Request] [Design] [Block] {b : Band}, b.OK →
    ∀ {x y}, |srad x - 3| ≤ 0.45 → High (T.sVal + s 267) (y - x) →
      High (s 267) (b.z y - b.z x)
  u : ∀ [Request] [Design] [Block] {b : Band}, Low 0 b.p →
    ∀ {x y}, |srad x - 3| ≤ 0.45 → High 0 (y - x) → High 0 (b.u y - b.u x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
