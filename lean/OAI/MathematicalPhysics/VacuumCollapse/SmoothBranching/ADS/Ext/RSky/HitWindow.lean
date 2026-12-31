module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# The legacy chart of a wave

Record the low geometry and width properties we use from `train`, `polar`,
`point` (from cylinder variables into the static plate). Through the
tube we keep both spatial and angular localization: the quantity `R`
governing screens and apertures, but *also* the directional signal
needed for application of the tests.

For the first year (`standard` port) include a comparison chart from
the stationary legacy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc G Harbor Set
open scoped FastInstances

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

namespace Wave
section
variable [Zoom] (a : Wave)

/-- Signal and radius localization. -/
structure Localized (c : K) (w : Plate.Pt K) : Prop where
  band : w ∈ Plate.band
  cone (h : Hall K) : h.s = a.p.s → h.Cone (a.d 254) w.1 w.2
  radius (h : Hall K) : h.s = a.p.s → |h.R w.1 - c| ≤ a.d 254 / 2

/-- Localization of the chart through the tube. -/
structure Scene (c : K) (z : TS K) : Prop where
  belt : z.pt ∈ phaseBelt
  dom : z.pt.1 ∈ AxK.polarDom
  lat : |z.2.1 2| ≤ 1.51
  band : z.pt ∈ Plate.band
  away : 0.07 * Hall.radius z.cart.1 ≤ AxK.cylrad z.cart.1
  here : a.Localized c z.cart
  near : ∀ w ∈ disc a.mist z.cart, a.Localized c w

def sigma (z : Cylinder K) : K := a.p.lens.sigma (a.train z)

/-- Sending by time and longitude. -/
structure Sends (p q : TS K) (t φ : K) : Prop where
  polar : q = Lens.send p t φ
  point : q.cart = Plate.shift t (Plate.rot φ p.cart)
  straight : IntK (φ / (2*K.pi)) → q.cart = Plate.shift t p.cart

structure Window : Prop where
  lies (z) : z ∈ a.tube → a.train z ∈ a.p.tube
  c (z) : z ∈ a.tube → (a.train z).c = z.1.c
  I (z) : z ∈ a.tube → (a.train z).I = 1
  L (z) : z ∈ a.tube → (a.train z).L = z.1.ψ - z.1.θ
  foot (x) : (a.base x).foot = a.base x
  sin (z) : z ∈ a.tube → (a.train z).u = span z.1.c * K.sin z.1.θ
  py (z) : z ∈ a.tube →
    (a.train z).2.2 2 = span z.1.c * K.cos z.1.θ / K.cos ((a.train z).2.1 2)
  scene (z) : z ∈ a.tube → a.Scene z.1.c (a.polar z)

  train : Paid a.mist a.tube a.train
  sigma : Paid a.mist a.tube a.sigma
  polar : Paid a.mist a.tube a.polar
  point : Paid a.mist a.tube a.point
  disc_point (z) : z ∈ a.tube → ∀ r ∈ Icc a.mist (a.w 400),
    MapsTo a.point (disc r z) (disc r (a.point z))

  loop (z) : z ∈ a.tube → ∀ h, a.Loop h →
    Sends (a.polar z) (a.polar (z.1+h,z.2)) h.t (h.ψ-h.θ) ∧
    a.sigma (z.1+h,z.2) = a.sigma z
  turn (z) : z ∈ a.tube → ∀ h, a.Turn h →
    Sends (a.polar z) (a.polar (z.1+h,z.2)) h.t (h.ψ-h.θ) ∧
    a.sigma (z.1+h,z.2) = a.sigma z
  axis (z) : z ∈ a.tube → z.1.c ≤ 0.11 → ∀ h : Label K, h.c = 0 → h.θ = 0 →
    Sends (a.polar z) (a.polar (z.1+h,z.2)) h.t h.ψ ∧
    a.sigma (z.1+h,z.2) = a.sigma z

end

variable (a : Wave)

/-- The same prescription as `polar` with stationary lens. -/
def staticPolar (z : Cylinder K) : TS K :=
  (z.1.t,Legacy.static.x (a.train z), Legacy.static.mom (a.train z))

def staticPoint (z : Cylinder K) := (a.staticPolar z).cart

def staticSigma (z : Cylinder K) := Legacy.static.sigma (a.train z)

structure WindowDay : Prop where
  scene (z) : z ∈ a.tube → a.Scene z.1.c (a.staticPolar z)
  day (z) : z ∈ a.tube → (a.staticPolar z).pt.1 ∈ Legacy.day
  polar (z) : z ∈ a.tube → Price (0.69 * s 800) (a.polar z - a.staticPolar z)
  point (z) : z ∈ a.tube → Price (0.69 * s 800) (a.point z - a.staticPoint z)
  sigma (z) : z ∈ a.tube → Price (0.69 * s 800) (a.sigma z - a.staticSigma z)
  sends (z) : z ∈ a.tube → ∀ h : Label K, h.c = 0 → h.θ = 0 →
    Sends (a.staticPolar z) (a.staticPolar (z.1+h,z.2)) h.t h.ψ ∧
    a.staticSigma (z.1+h,z.2) = a.staticSigma z

end Wave

class WindowTheory : Prop where
  glass [Zoom] (a : Wave) : a.Valid → a.Window
  day (a : Wave) : a.Valid → a.y.age = 0 → a.p = standard → a.WindowDay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
