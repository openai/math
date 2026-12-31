module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil

/-!
# Width conventions for the waves

Continuing the probe vocabulary. The units here are zoom rates.
Besides some convenience notions, we specify native width conditions for
inputs to waves. This is for activation in ADS `dann` (compare F.C on
sheared signatures).

The input to a wave in one band will have a native width test,
using the *one* scope of that band (and without roof restrictions).
Also a support condition. Contrast the field width test at activation
(`active`): it uses all the scopes (but with roof restrictions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL T.Glide D.Geo DSL.Geo

variable [Request] [Design] [Forecast] [Zoom]

def Climate (y : Slip) (b : Ann K) : Prop :=
  ∃ w ≤ y.f / y.page.v 244.95, b.Regular w

section
variable (y : Slip)

/-- Room in width choice with respect to time cost and current depth. -/
structure Legit (g : Gauge) (x : K) : Prop where
  lower : 0.76 * y.nextDialPrices.W ≤ g.time
  width : g.time + extra y ≤ g.ang
  kappa : kappa y x / 2 + extra y ≤ g.ang

def warmWidths (x : K) : Fin 4 → ℝ :=
  ![0.76 * y.nextDialPrices.W, 0.76 * y.nextDialPrices.W,
    warmRate y x + kappa y x / 2, warmRate y x]

def ZoneSafe (S : Set K) : Prop :=
  ∀ x ∈ field y ∩ S, disc (warmWidths y x 2) x ⊆ S

structure Day (T B : ℝ) : Prop where
  time : T ∈ Set.Icc (0.8 * (y.x * y.page.v 237)) (2 * (y.x * y.page.v 237))
  width : B ∈ Set.Icc (0.8 * (y.f / y.page.v 241.1)) (2 * (y.f / y.page.v 241.1))
end

/-! ## Probes in a coil -/

variable (y : Slip) (c : Coil)

def labelWidths (c : Coil) (g : Gauge) : Fin 3 → ℝ :=
  ![g.time, g.time, c.fee + g.ang]

structure Slipstream (c : Coil) (g : Gauge) (A : K → KV 3) (l : K → Launch K) : Prop where
  fair : Fair c.b g A
  arc : Arc l
  move : Set.MapsTo l delta (box (labelWidths c g) (l 0))

/-- A trajectory through one chord window, within weather motion rates. -/
structure Sample (g : Gauge) (A : K → KV 3) (a : K → Coord K) : Prop where
  arc : Arc a
  sector : ∃ z, c.Center z ∧ ∀ ⦃t⦄, t ∈ delta → c.wavy z (a t)
  legit : Legit y g (c.depth (a 0))
  probe : Probe c.b (scope y g Set.univ) A (c.pocket ∘ a)

structure Crown (c : Coil) (r : K) (l : Launch K) : Prop where
  pure : c.Pure l
  lower : Fuzzy 1e-5 (c.crest l)
  upper : Fuzzy (c.crest l) r

def here (l : Launch K) (v : K) : Coord K := c.wing.warp.unbend (l,v)

def depth (l : Launch K) (v : K) : K := c.depth (here c l v)

/-! ## Native width tests -/

structure Bed (i : Band y.page) (r : K) (l : Launch K) (v : K) : Prop
    extends Crown c r l where
  slope : Price 0 v
  pos : 0 < depth c l v
  low : Low (2 * y.f * i.scope) (depth c l v)

/-- Stamp test for functions on the launch labels. -/
structure Stamp (i : Band y.page) (r : K) (f : KV 3 → Launch K → KC) : Prop where
  support {A l} : f A l ≠ 0 → Crown c r l
  lifts : Lifts (Function.uncurry f)
  path {A l} : Slipstream c (activeGauge y i) A l → Arc (fun t => f (A t) (l t))

/-- Test for functions of labels and slope. -/
structure Native (i : Band y.page) (r : K) (f : KV 3 → Launch K → K → KC) : Prop where
  support {A l v} : f A l v ≠ 0 → Bed y c i r l v
  lifts : Lifts (fun p : KV 3 × Launch K × K => f p.1 p.2.1 p.2.2)
  path {A a} : Sample y c (activeGauge y i) A a →
    Arc (fun t => f (A t) (a t).1 (c.wing.warp.slope (a t)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
