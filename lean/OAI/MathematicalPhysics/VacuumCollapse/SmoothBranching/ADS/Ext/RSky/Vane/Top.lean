module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge

/-!
# Bridge launch and aperture facts: vocabulary

For photon-graph normalization (ADS `roptic`, especially crossings). Notation
for exposure at the very top of the wave bridge near rescaled radius `.24`.

A `Vane` collects launch data as needed here; geometry and renewals
contribute claims about the footprints, the waves and the cost of the
resulting optics, while the analysis of photon incidence in the narrow
band can largely be done with just this interface.

* `Quality`, `Rule` on the launch itself, including the curvature
  estimate tucked into `Quality.drop`.
* Sets `Needed` where we want very sharp agreement, and arc probes.
* `Awash` is rather opposite in purpose: we want good clearance to
  make a further change at such points, to normalize optics at lower
  inclinations — it is good for "hits".

Coordinate convention: most inputs are at fixed auxiliary angle,
in polar coordinates with **rescaled** radius `R` and latitude `y`,
i.e. the ordinary radius is `3 + spin*R`. Coordinate order `t φ R y`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Zoom]

local notation "X" => Fin 4 → K
local notation "SectionPoint" => Fin 3 → K

/-- Use the launch and grazing data belonging to the **next**
generation. The `launch` gives coordinates on the equator, `t φ R`.
`hub` uses argument order `t R φ` as in `Ledger`. -/
structure Vane where
  launch : K → (X) → SectionPoint
  hub : K → Relay.Grazing K
  d : K
  dw : ℝ
  /-- Slow frequency (nonzero; use throughout the iteration). -/
  μ : K
  /-- Legacy period to use (short up through year twenty). -/
  τ : K
  now : Slip
  next : Slip
  /-- For paying across a variable aperture. -/
  surcharge : K

namespace Vane
variable (b : Vane)

def Collar (z : X) : Prop :=
  |z 2 - 0.24| ≤ 2 * b.d ^ s 271 ∧ |z 3| ≤ 2 * b.d ^ s 271

def Top (z : X) : Prop :=
  0.24 - b.d ^ s 273 ≤ z 2 ∧ z 2 ≤ 1.3 ∧ |z 3| ≤ 1.52

def x (v : K) (z : X) : K :=
  let p := b.launch v z
  (b.hub v).x (p 0) (p 2) (p 1)

def a (v : K) (z : X) : K :=
  let p := b.launch v z
  (b.hub v).a (p 0) (p 1)

def q (v : K) (z : X) : K :=
  b.x v z - b.a v z

/-- Needed sets for estimates: use thresholds `53.6`, `0.01`, and
`0` from low precision to high (the last for exact agreement). -/
def Needed (r v : K) (z : X) : Prop :=
  b.Top z ∧ (b.Collar z → b.q v z ≤ r * b.now.width.wide)

/-- A clearance criterion: it's good to make the new correction
here. Either deep, or with sufficient penetration in the collar. -/
def Awash (v : K) (z : X) : Prop :=
  0.09 ≤ z 2 ∧ z 2 ≤ 0.24 + b.d ^ s 273 ∧ |z 3| ≤ b.d ^ s 275 ∧
    (b.Top z →
      51.9 * b.now.width.wide ≤ b.q v z ∧ b.a v z ≤ 0.001 * b.now.width.wide)

def spatialFee : ℝ := b.dw * (T.sVal + s 272.6)

def hubFee : ℝ := b.dw * s 372

def angularFee : ℝ := if b.now.age.val ≤ 20 then b.hubFee else 0.000001 * b.now.fee.wide

def fee : ℝ := max b.spatialFee b.angularFee

def Wisp (p p' : SectionPoint) : Prop :=
  High b.hubFee (b.μ * (p' 0 - p 0)) ∧ High b.hubFee (p' 1 - p 1) ∧
    High b.spatialFee (p' 2 - p 2)

def Moves (ang core : ℝ) (v v' : K) (z z' : X) : Prop :=
  High ang (v' - v) ∧ High ang (b.μ * (z' 0 - z 0)) ∧
    High ang (z' 1 - z 1) ∧ High core (z' 2 - z 2) ∧ High core (z' 3 - z 3)

/-- Sharp motion: inexpensive angle and clock motions together with
the small depth movement needed for the openings. -/
def Wind (v v' : K) (z z' : X) : Prop :=
  b.Moves b.angularFee b.fee v v' z z' ∧
  High 0 ((b.q v' z' - b.q v z) /
    (|b.q v z| + b.next.width.wide + b.a v z * b.surcharge))

/-- Probe arcs on which we'd like even the induced optics
(tested in polar momenta with variation `High fee`) to be arcs. -/
def probes : Set (K → K × (X)) :=
  {p | Arc p ∧ ∀ t ∈ delta,
    b.Needed 53.6 (p t).1 (p t).2 ∧ b.Collar (p t).2 ∧
    b.a (p t).1 (p t).2 ≤ 56 * b.now.width.wide ∧
    b.Wind (p 0).1 (p t).1 (p 0).2 (p t).2}

/-- Motion relative to the equatorial coordinates read from a
point. -/
def offset (v : K) (z : X) : SectionPoint :=
  fun i => b.launch v z i - z i.castSucc

/-- Customize widths per initialization of the vane; launch claims. -/
structure Quality : Prop where
  surcharge_pos : 0 < b.surcharge
  surcharge_fee :
    ExactPrice ((s 260 : ℝ) / s 800 * b.now.fee.wide) b.surcharge
  lifts : LiftsOn (fun p : K × (X) => b.launch p.1 p.2) {p | b.Collar p.2}
  periods (v : K) (z z' : X) (j k : K) :
    b.Collar z → z' 2 = z 2 → z' 3 = z 3 →
    IntK j → IntK k →
    z' 0 = z 0 + j*b.τ →
    z' 1 = z 1 + k*(2*K.pi) →
    b.offset v z' = b.offset v z
  small (v z) : b.Collar z → Cart.size (b.offset v z) ≤ 10 * |z 3|
  drop (v z) : b.Collar z →
    let m := b.d ^ s 800
    |b.offset v z 2 - (0.26/0.75/2)*(z 3)^2| ≤
      1e-10*(z 3)^2 + (m*K.sqrt (K.sqrt m)) * |z 3|
  wage (v : K → K) (z : K → (X)) : Arc v → Arc z →
    (∀ t ∈ delta, b.Collar (z t) ∧
      b.Moves b.hubFee b.spatialFee (v 0) (v t) (z 0) (z t)) →
    Arc (fun t => b.launch (v t) (z t)) ∧
      ∀ t ∈ delta, b.Wisp (b.launch (v 0) (z 0)) (b.launch (v t) (z t))
  drift (v v' z z') :
    b.dw = 1 → b.Collar z → z' 2 = z 2 → z' 3 = z 3 →
    Price (1.1 * s 800) (b.launch v z 2 - b.launch v' z' 2)
  low (v z) :
    |z 2 - 0.24| ≤ b.d ^ s 271 → |z 3| ≤ b.d ^ s 271 →
    ∀ j ∈ Set.Icc 1 3, ∀ h, Cart.size h ≤ 1 →
    Cart.size (iterZ j (b.launch v) z h) ≤ (b.d ^ s 720)⁻¹

/-- These launches are to propagate along the ruling direction. For the
optical incidence analysis we need an exact tangency at the equator:

* `spin` is the photon width;
* `g` is the polar metric at **unscaled** position;
* `u` is in ordinary polar coordinates;
* test a null tangent vector whose dual restricts on the equatorial
  tangent space to the specified covector.
-/
def Rule (spin : K)
    (g : K → (X) → Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∀ (v : K) (z : X), |z 2 - 0.24| ≤ b.d ^ s 271 → z 3 = 0 →
    let h := g v (Function.update z 2 (3 + spin * z 2))
    ∀ u : X,
    let p := h.mulVec u
    u ⬝ᵥ p = 0 → 0 < u 3 →
    p 0 = -1 →
    p 1 = -K.sqrt 27 * (1/2 + (spin * z 2)/10^5) →
    p 2 = (b.hub v).ζ (z 0) (z 2) (z 1) →
    difZ (b.launch v) z (Function.update u 2 (u 2 / spin)) = 0

end Vane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
