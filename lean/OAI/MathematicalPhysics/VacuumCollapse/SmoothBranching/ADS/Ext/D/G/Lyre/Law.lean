module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Transition oscillators: guarantee

* `Armor`: inversion packets/calibration, perturbation criterion
  and kernel liftability guarantees.
* `Package`: also frequency size bound, shutter propagation, renderer
  width criterion, axial motions, badge warranties, legacy scene,
  reading the unboosted physical symbol.
* `Theory`: furnishes a package for any skin in the setting of a ready
  concert.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc Head Axis T.Glide
open scoped Matrix

section
variable [Zoom]

/-- Unboosting a secular window. `g` is the nominal cartesian metric
at the point. Input momentum `k` is also in cartesian coordinates. -/
structure Unboost.Face (b : Unboost) (w : Window) (z : K4) (g : KM) (k : K4)
    (A N : ℝ) : Prop extends b.Mark w z g where
  jac_price : Price (-w.fee) b.J
  jac_det : Low w.fee b.J.det
  jac_inv : Price (-w.fee) b.J⁻¹
  u_price : Price (-w.fee) b.unit
  u_low : Low w.fee b.unit
  dilation : ExactPrice A b.α
  lower : Price 0 b.Γ
  upper : Price 0 b.upper
  pol : Price (-w.fee) b.P
  vel : Price 0 b.vel
  bg : Price (-w.fee) (b.Y g)
  bg_inv : Price (-w.fee) (b.Y g)⁻¹
  phase : ∃ t : K, ExactPrice (-(N + 2 * A)) t ∧
    Price A ((t : KC)⁻¹ • (b.Jᵀ *ᵥ (algebraMap K KC ∘ k)) - Dilation.e)

variable [Request] [Design] [Forecast] [E.Size] {m : Menu}

/-- Complete oscillator guarantees. -/
structure Skin.Package (s : Skin m) (a : Ann K) : Prop extends s.Armor a, s.Parade where
  attached (h) {a} : Attached (s.b.wing h) a → s.b.Lit h a
  pad (h) {x} : x ∈ s.footprint h → Stave.Bright ((s.b.chart h).pad x)
  price (i) : s.plan.Has i → Price (-s.cost) i
  propels (h) : s.enjoys h → s.Propels h (s.f * (db m * 2.1))
  focus : s.kit.Focus s.cost
  exhibition : s.Exhibition a
  xi (i) : s.plan.Has i → ∀ x ∈ s.plan.face i,
    s.xi (whistle i) x * star (s.xi (whistle i) x) = 1 ∧
      Hol (s.xi (whistle i)) (disc s.baseWidth x)
  ribbon (h) : s.Ribbon a h
  logo (i) : s.plan.Has i → (score i).sec → ∀ z ∈ (s.window i).S, s.Logo i z
  unboost (i) : s.plan.Has i → (score i).sec → ∀ z ∈ (s.window i).S,
    (s.unboost i z).Face (s.window i) z (nominal a ((s.window i).chart z))
      (s.b.mom (score i) true ((s.window i).chart z))
      (s.f * Spice.dilation m) (s.f * Spice.hard m)

end

class Theory [Request] [Design] [Forecast] [Head.Flute] [E.Size] : Prop where
  furnish [Zoom] {m : Menu} {p : Head.Concert m} {s : Skin m} :
    p.Ready → s.b = p.roll → s.f = p.f → s.Setting p.A p.d →
      s.Package p.A

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
