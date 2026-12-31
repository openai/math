module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook

/-!
# Steering at emission: profile kit

For the last (paying) test of each active lane the stress has
an accurate explicit leading term. This file describes desired
leading profiles. Given a target return shape, the kit specifies
amplitudes to be produced by the product of scalar launches at
the transaction. For a glider, this gives independent control
of contributions at each internal whistle tone. For a carrier,
the two emitted polarizations are set independently via a pair
of twin transactions; one of them costs an extra slope factor.

Cf. the real screen lead of ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Spool

variable [Request] [Design] [Forecast] [Zoom]

abbrev PairC := Fin 2 → KC

/-- Earnings may pay this small fee. -/
abbrev inkFee (c : Chance) := c.ω * 1e-17

/-- Detuning response allowed valuation. -/
abbrev toll (c : Chance) := c.ω * 1e-19

/-- Basic price of emission-stress. -/
abbrev rate (c : Chance) : ℝ :=
  -3 * (c.ω * ADS.c 25) + 5 * c.dWidth + c.ω

/-- Extra cost of the weak polarization. -/
abbrev hue (c : Chance) (i : Fin 2) : ℝ :=
  if i = 0 then c.dWidth else 0

/-- Kit of injection and return profile coefficients. -/
structure Kit (f : Gateway) where
  pot : f.Detuner → K
  boost : f.Glider → K
  widthD : f.Glider → K
  ink : f.Emit → PairC
  widthE : f.Cell → KC

namespace Kit

variable {f : Gateway} (k : Kit f)

structure Good : Prop where
  lift_pot : Lifts k.pot
  lift_boost : Lifts k.boost
  lift_widthD : Lifts k.widthD
  lift_ink : Lifts k.ink
  lift_widthE : Lifts k.widthE
  pot : Price 0 k.pot
  boost : Price (-toll f.c) k.boost
  low (j) : Low (toll f.c) (k.boost j)
  det (j) : 0 < k.widthD j ∧ Glider.Bright (k.widthD j)
  gap {j l} : j ≠ l → j.1 = l.1 → Glider.Bright (k.widthD j - k.widthD l)
  ink : Price 0 k.ink
  limited (a) : Limited (k.widthE a)
  emit (a) : 0 < (k.widthE a).re ∧ Glider.Bright (k.widthE a).re

/-- Product to arrange at a detuner/all signs. -/
def requestD (d : f.Detuner) (y o : K) : KC :=
  KC.ofK (k.pot d * (f.bell (.inl d) y * o))

/-- Product to arrange at an emitter/positive sign. -/
def requestE (d : f.Emit) (y : K) (o : PairC) : KC :=
  KC.ofK (f.bell (.inr d) y) * (k.ink d ⬝ᵥ o)

/-- Profile of the resulting source, paired with the conjugate
glider wave. Feed in the desired tone weights at current slice.
-/
def profileD (j : f.Glider) (x y : K) (o : f.Detuner → K) : K :=
  mon (rate f.c) * k.boost j *
    K.exp (-k.widthD j * (f.across j.1 x)^2) *
    ∑ i, K.cos (f.signal (j.1, i) x) * (f.bell (.inl (j.1, i)) y * o (j.1, i))

/-- Profile of the resulting source, in transport test.
The bell set `s` should contain precisely the cells aiming
at this target (and harmonic) contributing at y.
-/
def profileE (j : f.Target) (x y : K) (o : f.Cell → PairC)
    (s : Finset f.Cell) (i : Fin 2) : KC :=
  mon (rate f.c + f.c.ω + hue f.c i + inkFee f.c) *
    ∑ a ∈ s, (f.bell (.inr (a, true)) y : KC) *
      KC.exp (-k.widthE a * (f.across (f.port j).1 x)^2) * o a i

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
