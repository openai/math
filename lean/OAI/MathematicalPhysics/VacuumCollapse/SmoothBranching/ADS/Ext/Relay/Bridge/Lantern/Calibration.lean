module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens

/-!
# Criterion for calibrating bridge lanterns

The stable torque test here uses nearly round screen equations,
a small twist, and physical readings of two columns at two times.

* Use the tail axes z (longitude) and ρ (transverse radius).
* At launch, the u column in the ρ direction (slightly adjusted)
  lies in a tile; n is for the z direction and v its leaf version.
* Calibrate by a constant chirp; e.g., no choice of sign depending
  upon which hemisphere.
* Besides local geometry, the hypotheses are about
  screen coordinates. With one extra probe (at affine time 0.3)
  we don't need any *initial velocity* calculations in these coordinates.

Cf. ADS rgeo on torque.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc
open Stave Lens
open scoped Matrix
open Geod

namespace Cal

open Set
open ZoomCalc.Cart (size)

variable [Zoom]

/-- The optical setting. `r` is the lens gear; `b`
is a fee (no size needed); `t` is the target time on the pencil. -/
structure Scene (o : Shaft) (t : K) (f : Shot K) (r : Gear) (b : ℝ) : Prop where
  token : ∃ h, Token h f o.d o.f (o.ℓ,t)
  q : f.q o.ℓ = Chirp.q 1 1
  p : f.p o.ℓ = Chirp.p 1 1 (-1/1000)
  port : f.port = 1e-10
  cost : 0 ≤ r.cost
  fee : 0 ≤ b
  η : 0 ≤ r.η

/-- Single positions using the rescaled screen clock of the round
equations (`u` here in screen time units). -/
structure Station (o : Screen) (e u : K) : Prop where
  ready : ∃ h w, o.Ready h w (o.time u)
  placed : o.Placed u
  metric : size (o.A u - 1) ≤ e
  rate : size (difZ o.A u 1) ≤ e
  cross : size (o.D u) ≤ e
  col_u : Round.follows u e o.xu
  col_n : Round.follows u e o.xn
  col_v : Round.follows u e o.xv

def peek : K := 0.3

/-- Signal readings. `lam` may have either sign.
`amp` is a signed amplitude for the angular
oscillator of the longitude column; `start` the start lap.
`p` is a small parameter; with p³⁰ for the
size of an angular defect, `tv`. -/
structure Signal (o : Screen) (t p lam amp start e : K) : Prop where
  amp_ok : |amp| ∈ Icc 0.7 1
  start_ok : start ∈ Icc 0 0.9
  span : |start + t| ≤ 1.25
  scale : |abs lam - 1| ≤ p
  time : o.time = fun u => u/lam
  weight : o.weight = fun _ => 1/9
  factor : o.factor = 1/9 / lam

  twist : o.twist ∈ Icc 0.0001 0.0002
  kappa : o.kappa = 0
  tv : |o.tv| ∈ Icc (p^30 / 10) (10*p^30)
  central : o.d.j o.ℓ 0 ∈ Icc 8 10
  axes : ∃ z, |z| ≤ p ∧ o.lo = !![z,1;1,0]

  error : e ∈ Icc 0 p
  here : Station o e (lam*t)
  zero : Station o e 0
  probe : Station o e (lam*peek)
  det_price : Price 0 (o.g t).det

  u₀ : size (o.xu 0 - ![1,0]) ≤ p
  radial : |o.xu (lam*peek) 0 - Round.cosh peek| ≤ p
  n₀ : size (o.xn 0 - ![0,amp*K.cos start]) ≤ p
  n₁ : size (o.xn (lam*peek) - ![0,amp*K.cos (start+peek)]) ≤ p

/-- Calibrated at the requested time. -/
structure Bright (o : Shaft) (t : K) (f : Shot K) (r : Gear) (b : ℝ) (p : K) : Prop where
  center : f.Center b r (o.ℓ,t)
  jac : Low 0 (o.jac t).det
  square : Geod.bil (o.g t)⁻¹ (o.grad t) (o.grad t) ∈ Ioc 0 (p^55)
  norm : ExactPrice 0 (Geod.bil (o.g t)⁻¹ (o.grad t) (o.grad t))
  charge : ExactPrice 0 (f.charge (o.ℓ,t))
  ds : Price 0 (difZ (f.screen 0) (o.ℓ,t) (0,1))
  rate : ExactPrice 0 (f.rate (o.ℓ,t))
  speed : 1e-20 ≤ f.rate (o.ℓ,t)
  separation : ExactPrice 0 (f.separation (o.ℓ,t))

end Cal

class CalTheory : Prop where
  works : ∃ c : ℝ, 0 < c ∧
    ∀ [Zoom] {o : Screen} {t p lam amp start e f r b},
      Cal.Scene o.toShaft t f r b →
      p ∈ Set.Ioc 0 (K.real c) → ExactPrice 0 p →
      Cal.Signal o t p lam amp start e →
      Cal.Bright o.toShaft t f r b p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
