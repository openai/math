module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Stone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PayG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPayload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy

/-!
# From the pump to launch

Reflecting proof. The facts at station and on dial variations that we
need to launch the exterior construction (ADS chapter G). See the
reference cones in `Pulse.Payload`; the pulse profile geometry extends
to the station perturbations.

Besides the widths we need the following.

* Gauge: while dialing changes the wall datum, it stays clean near
  the cut for the pencils.
* Analytic motion even though stationarity is imposed at just the
  original dial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

/-- Pulse data for an angular tier and dial setting. -/
def stage (p : ℝ) (z : Dial) : Pulse.Stage :=
  ⟨Shade.plan p, Lens.tri, Beacon.pilot.width, Dress.speed.ν, Shade.front z⟩

/-- Properties at a dial setting. -/
structure Tablet (z : Dial) : Prop where
  tier {p} (hp : DialTier p z) : (Shade.plan p).p = p
  payload {p} (hp : DialTier p z) :
    ∃ g₀, Pulse.Payload (stage p z) g₀ (Dress.g z) Beacon.pilot
  pivot : Price (s 510) (Shade.Q z - Lens.tri)
  /- The reference graphs -/
  cut (σ) : (Shade.front z).cut σ = Lens.cut
  even (σ θ) {χ} (hx : χ ∈ Pulse.lane Beacon.pilot.width) (n) :
    (Shade.front z).face σ θ χ (-n) = (Shade.front z).face σ θ χ n
  near (σ θ) {χ} (hx : χ ∈ Pulse.lane Beacon.pilot.width) (n) :
    Price (2 * (s 800 : ℝ))
      ((Shade.front z).face σ θ χ n - (Shade.front Dress.z₀).face σ θ χ n)
  /- Structural conditions on the metric -/
  regular : RegularZ (s 840) (Function.uncurry (Dress.g z)) (Set.univ ×ˢ moat)
  per : Lab.PerT (Dress.g z) moat
  deck : Lab.DeckT (Dress.g z) moat
  invt : Lab.InvtT (Dress.g z) moat
  sure : Sure (central z)
  /- Sampled metric on the moat -/
  price (θ) {x} (hx : x ∈ moat) : Price 0 (stone z θ x)
  inverse (θ) {x} (hx : x ∈ moat) : Price 0 (stone z θ x)⁻¹
  det (θ) {x} (hx : x ∈ moat) : (stone z θ x).det < 0
  symm (θ) {x} (hx : x ∈ moat) : (stone z θ x).IsSymm
  ein (θ) {x} (hx : x ∈ moat) : WAction.B kZ (stone z θ) x = 0
  radial (θ) {x} (hx : High (c 170) (kZ x)) :
    (stone z θ x - backdrop x) *ᵥ ktx 0 (ksp x) = 0
  wall (θ) {x} (hx : kZ x = 0) (ht : High (c 170) (x 0 - K.pi / 2)) :
    stone z θ x = backdrop x

/-- The screen output used to begin launching (also use `DressBasic`). -/
class Spoke : Prop where
  worthy : Pilot.Worthy Beacon.pilot
  close : BoundAF Beacon.pilot.width 2 1 (s 260) (Beacon.pilot.g - schwarz 1)
  speed : Price (s 550) Dress.speed
  tri : Lens.triᵀ * Lens.tri = 1
  tri_price : Price (0.45 * (s 600 : ℝ)) (Lens.tri - 1)
  cut_even (n) : Lens.cut (-n) = Lens.cut n
  cut_regular : RegularZ 2 Lens.cut Set.univ
  cut_width : RegularZ (1 + 3 * a₁ / 5) Lens.cut Set.univ
  cut_price (n) : Price (s 570) (Lens.cut n - K.pi / 2)
  tablet {z} (hz : Vol z) : Tablet z
  station (θ) {x} (hx : kZ x = 0) : stone Dress.z₀ θ x = backdrop x
  /- Dependencies -/
  twist_face {z z' φ} (hz : Vol z) (hz' : Vol z') (hφ : Twist φ z z')
      (σ θ) {χ} (hx : χ ∈ Pulse.lane Beacon.pilot.width) (n) :
    (Shade.front z').face σ θ χ n = (Shade.front z).face σ (θ + φ) χ n
  twist {z z' φ} (hz : Vol z) (hz' : Vol z') (hφ : Twist φ z z') (θ) {x} (hx : x ∈ moat) :
    stone z' θ x = stone z (θ + φ) x
  arc_face {z} (hz : FullLine z) (σ θ) {χ} (hx : χ ∈ Pulse.lane Beacon.pilot.width) (n) :
    Arc (fun t => (Shade.front (z t)).face σ θ χ n)
  arc {z} (hz : FullLine z) (θ) {x} (hx : x ∈ moat) : Arc (fun t => stone (z t) θ x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
