module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

/-!
# Scene and rail geometry at any active node

Coupons have a polynomially-chirped carrier, and a rail whose
momentum is the full phase gradient. These data enter the
transaction expansion, where variables are restricted to
`(b,X,s)` on an aperture (F D5). In particular, while we
use liftability across the sheet, we do not require formulas
analytic in the aperture index.

This file specializes the inputs of `Taylor.Sensor` and
the geometry estimates to an atlas. The aperture can be
chosen by the caller (e.g., cut slot or wage slot); the
clock cover time and passive variable are not part of the scene.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Place Elastic Elastic.Taylor Elastic.Taylor.Oven ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Place.Atlas
variable (a : Atlas b) (c : a.Cell)

/-- Penrose point with U=0. -/
def tile (x : KV 3) : KV 4 := ![0, x 0, x 1, x 2]

def glasses (n : Node b.page) (cash : K) (area : Set Oven.Pnt) : Taylor.Scene where
  area := area
  ν := a.lamp.τ^3
  Λ := ((a.lensAt c).unit b.ann a.lamp)^2 * b.lam
  g x := (a.lensAt c).metric b.ann a.lamp (tile x)
  d := b.d
  w := b.i 50
  τ := a.lamp.τ
  ζ := a.lamp.τ^13 * (a.lensAt c).tc.frequency b.ann (cash*b.mz)
  germ := (a.lensAt c).tc.germ b.ann b.lam
  sRef := a.s c n

def rail (r : Ray b.page) (x : Chit b.page K) : Taylor.Rail where
  x := (a.line c r).vX
  z := (a.line c r).vZ
  weight := b.boost r.node.date * a.weight c r x
  curve := (a.line c r).curve
  shearA := a.lamp.τ^13 * (x ⬝ᵥ (a.line c r).shearA)
  shearX := a.lamp.τ^13 * (x ⬝ᵥ (a.line c r).shearX)
  p y := a.graver c r x (tile y)

end Place.Atlas

namespace Elastic.ScopeGlass

/-- Aperture contained in the price-zero patch, with some room. -/
structure Wide (b : Book) (area : Set Oven.Pnt) : Prop where
  price : ∀ x ∈ area, Price 0 x
  wide : ∀ x ∈ area, disc (b.i 50) x ⊆ area

def Through (s : Taylor.Scene) (l : Rail) : Prop :=
  ∀ x ∈ s.area, ∀ t ∈ Set.Icc (0 : K) 1,
    x + (t * (s.sRef - x 2)) • l.ray s ∈ s.area

/-- Polynomial input fee, charged by germ order for germ data. -/
def toll : LegKnob → ℕ
  | .germ v => germFee v
  | _ => 1

def flatQ (l : Rail) : SW.Vec K :=
  ![1, -l.z, -l.x, l.cost]

def flatCo (l : Rail) : Fin 2 → SW.Vec K :=
  ![![0,1,0,-l.z], ![0,0,1,-l.x]]

def flatH (l : Rail) (i : Fin 2) : SW.Mat KC :=
  (SW.pols (flatCo l) i).map KC.ofK

variable [FrameTheory]

/-- The scene hypotheses plus some ancillary estimates at a rail. -/
structure Reading (b : Book) (s : Taylor.Scene) (l : Rail) : Prop where
  sound : s.Sound
  valid : Through s l → l.Valid s Rung.freq
  x : Price 0 l.x
  z : Price b.narrow l.z
  tilt : Price b.narrow (l.tilt s)
  weight : Price (-b.i 21) l.weight
  low : Low (b.i 21) l.weight
  knows (k) : Price (-(toll k * b.i 21)) (l.knows s Rung.freq k)
  setup (x) (hx : x ∈ s.area) : (s.bench l.p x).Setup
  grad (x) (hx : x ∈ s.area) :
    Price (0.09*b.d) ((s.t Rung.freq) • l.p x - l.weight • flatQ l)
  q (x) (hx : x ∈ s.area) : Price (0.09*b.d) ((s.bench l.p x).q - flatQ l)
  u (x) (hx : x ∈ s.area) : Price (0.09*b.d) ((s.bench l.p x).u - Glass.plane)
  h (x) (hx : x ∈ s.area) (i) : Price (0.09*b.d) ((s.bench l.p x).h i - flatH l i)

/-- Lens data. -/
structure Focused (a : Atlas b) : Prop where
  sound (c) (n : Node b.page) {cash area} : a.works c n.job → Price (-b.i 4) cash → Wide b area →
    (a.glasses c n cash area).Sound
  reads (c) (n : Node b.page) {cash area} (r : Ray b.page) (x) : a.works c n.job → Price (-b.i 4) cash → Wide b area →
    r.node.job = n.job → Bazaar.Small b x → r.cap x ≠ 0 →
      Reading b (a.glasses c n cash area) (a.rail c r x)
  cap (c) (r : Ray b.page) (x) : a.works c r.node.job → a.rail c r (r.cap x) = a.rail c r x
  zeta (c) (n : Node b.page) {cash} (area) : Price (-b.i 4) cash → Price 0 (a.glasses c n cash area).ζ
  currency (c) : Price (-b.i 4) (a.currency c)
  germ (c v) : Price (-(germFee v * b.i 4)) ((a.lensAt c).tc.germ b.ann b.lam v)
  germ_lifts (v) : Lifts (fun c => (a.lensAt c).tc.germ b.ann b.lam v)
  knows_lifts (n cash area k) : LiftsOn
    (fun p : a.Cell × Ray b.page × Chit b.page K =>
      (a.rail p.1 p.2.1 p.2.2).knows (a.glasses p.1 n cash area) Rung.freq k)
    {p | (a.rail p.1 p.2.1 p.2.2).weight ≠ 0}

end Elastic.ScopeGlass

end
namespace Elastic.ScopeGlass
open Place ZoomCalc

class LensTheory [FrameTheory] : Prop where
  focused [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
    {r} {s : Sprite b r} {o tests} : a.Credential s o tests → Focused a

end Elastic.ScopeGlass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
