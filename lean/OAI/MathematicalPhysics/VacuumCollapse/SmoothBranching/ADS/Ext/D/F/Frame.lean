module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance.Chance

/-!
# The two emission calculations

Radial conventions for the fan and the station solve. Compare ADS demit.
We use two WKB solves on *overlapping* regions. The fan split works well out to the
clear end, but we hand over to the station solve on a collar at a convenient positive
depth, allowing it to change the metric on the whole remaining region.

`Frame`: frame of work. Depth increases **inward** (thus decreasing depth as
we proceed from fan split to emission).

* `span`: where we are willing to work (rough symmetric band size).
* `width`: limit on the positive side for the new WKB solve.
* `neg`: tapered limit on the negative side.

The whole region `work` where we keep increments allows much more negative depth,
to facilitate retarded waves leaving the negative margin, and shutters outside the
solve region.

On the collar:

* `trim`: how much prior metric to retain (on top of a stationary reference).
* `hook`: how much of the equation to enforce afresh.
* `seat`: mask on which we do special, expensive-tag classing of the prior metric.

All radial limits include a halo (standard-part weak inequalities). This also makes
many cases clopen, so for instance differentiating through the edge of a band
needs no buffer argument. Actual masks are ordinary smooth cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra

/-- Frame of work: fan split, or emission stations. -/
inductive Act
 | fan
 | emit
deriving DecidableEq

variable [Request] [Design] [Forecast] [Zoom]

/-- Frame with common parameters. -/
structure Frame extends Chance where
  act : Act

def Chance.fan (c : Chance) : Frame := ⟨c, .fan⟩
def Chance.emit (c : Chance) : Frame := ⟨c, .emit⟩

namespace Frame

variable (p : Frame)

abbrev depth := p.b.level
abbrev L : K := p.d.Ldiam

def span : K := match p.act with
 | .fan => p.L
 | .emit => p.boxEnd

def len : ℝ := match p.act with
 | .fan => 2 * p.db
 | .emit => p.ω * 0.270

def width : K := match p.act with
 | .fan => 1e-10 * p.L
 | .emit => mon (p.ω * 0.272)

abbrev base (Y : K) : K := 1e-6 * p.floor p.span Y
abbrev neg (Y : K) : K := 1e-8 * p.floor p.span Y

/-- Cost for tangential derivatives of soft fields. Less than the length exponent. -/
def tang : ℝ := match p.act with
 | .fan => p.db * 1.99
 | .emit => p.ω * 0.269

/-- Within a positive limit, allowing infinitesimal overshoot. -/
def within (u x : K) : Prop :=
  ∀ ε : ℝ, 0 < ε → x ≤ (1 + K.real ε) * u

def workX (x : K) : Prop :=
  within (0.3 * p.L) (-x) ∧ within p.width x

/-- Where increments may live, including all negative depth of the work chamber. -/
def work : Set (Fin 4 → K) := {X | p.workX (p.depth X)}

/-- Lower bound (on depth x), at angle Y. -/
def wake (x Y : K) : Prop := within (p.base Y) (-x)

/-! ### Masks

Functions below can be applied to depth (`X` suffix) or Cartesian coordinates.
We list plateau and support ranges, with a little room to spare.
-/

/-- Switch on between a and b (either direction). -/
def switch (a b x : K) : K := ((x - a) / (b - a)).smoothTransition

/-- Clear out prior work: 0 on [-.0001 L, .05 width], 1 off [-.0002 L, .1 width]. -/
def trimX (x : K) : K :=
  1 - switch (-1.9e-4 * p.L) (-1.1e-4 * p.L) x *
    switch (0.09 * p.width) (0.06 * p.width) x

/-- Where to enforce the equation: 1 on [-2e-6 L, .5 width],
0 off [-4e-6 L, .8 width]. -/
def hookX (x : K) : K :=
  switch (-3.9e-6 * p.L) (-2.1e-6 * p.L) x *
    switch (0.79 * p.width) (0.51 * p.width) x

/-- Tag aperture on prior work.
Fan: 1 on [-1e-5 L, 2.003 L], 0 off [-2e-5 L, 2.01 L].
Emission: 1 on [-1e-5 L, 1.1 width], 0 off [-2e-5 L, 2 width].
-/
def seatX (x : K) : K :=
  switch (-1.9e-5 * p.L) (-1.1e-5 * p.L) x * match p.act with
   | .fan => switch (2.009 * p.L) (2.004 * p.L) x
   | .emit => switch (1.9 * p.width) (1.2 * p.width) x

def trim := p.trimX ∘ p.depth
def hook := p.hookX ∘ p.depth
def seat := p.seatX ∘ p.depth

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
