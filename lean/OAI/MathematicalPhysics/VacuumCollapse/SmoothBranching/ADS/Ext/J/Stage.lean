module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Fixed junction parameters

ADS, "Local model and hypotheses": stationary setup parameters.
They remain fixed during the pilot feedback.

All exponents used with the price calculus are standard real numbers,
including those computed from a `Menu`. For example, `β` is the
exponent relating frequency `F` and auxiliary large parameter `n`,
as in the manuscript. The weight in the parameters gives a change of
units, so a price written `p.fy z` corresponds to `F^(-z)`; similarly
`p.ny z` corresponds to `n^(-z)`.

Temporal frequencies in the data come in two lattices. We keep this
flexibility (the slow lattice can be trivial). `Clk.mesh` gives a
frequency mesh fine enough for bias rounding, also containing
the two lattices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

structure Params where
  m : Menu
  weight : ℝ
  weight_pos : 0 < weight

namespace Params

variable (p : Params)

/-- Cast slot value. -/
abbrev v (q : ℚ) : ℝ := p.m.v q

/- The slot choices below all refer to F-units unless specified.
The annotations mention their intended uses. -/

/-- Nominal K. -/
abbrev cost := p.v 230

/-- Small divisor loss. -/
abbrev e := (p.v 230.5)⁻¹

/-- Further small divisor loss, separating two bond interaction scales. -/
abbrev e' := (p.v 230.55)⁻¹

abbrev β := (p.v 230.65)⁻¹

/-- Angular cutoff exponent. -/
abbrev s₀ := (p.v 230.7)⁻¹

/-- Gap width exponent. -/
abbrev w := (p.v 230.75)⁻¹

/-- Denominator exponent for the rational test. -/
abbrev ν := (p.v 230.9)⁻¹

/-- Coarse temporal spectral widths and some low rates in the gap. -/
abbrev b' := (p.v 231)⁻¹

/-- Generic allowance for geometry. Some applications supply much
smaller widths. -/
abbrev geom := (p.v 231.1)⁻¹

/-- Belt exponent in n-units. -/
abbrev R := p.v 230.25

/-- Harmonic exponent allowance in n-units. -/
abbrev H₀ := p.v 230.38

/-- Detuning exponent for Φ in n-units. -/
abbrev D₀ := p.v 230.45

abbrev entry := p.v 231.9

abbrev meshCost := p.v 232

abbrev fy (z : ℝ) := p.weight * z

abbrev ny (z : ℝ) := p.fy (p.β * z)

def F := mon (p.fy (-1))
def n := mon (p.fy (-p.β))
def α := mon (p.fy ((1 - p.β) / 2))
def a := mon (p.fy p.cost)

end Params

/-- Index pair of a coarse tone. -/
abbrev Tone := K × K

structure Clk where
  axial : K
  fast : K
  slow : K
  mesh : K

namespace Clk

variable (c : Clk)

def tone (i : Tone) : K := i.1 * c.fast + i.2 * c.slow

def IsTone (i : Tone) : Prop :=
  IntK i.1 ∧ IntK i.2 ∧ (c.slow = 0 → i.2 = 0)

def OnMesh (f : Freq) : Prop :=
  IntK (f.1 / c.mesh) ∧ IntK (f.2 / c.axial)

def period : K := 2 * K.pi / c.mesh
def zperiod : K := 2 * K.pi / c.axial

structure Valid (p : Params) : Prop where
  axial_pos : 0 < c.axial
  fast_pos : 0 < c.fast
  slow_nonneg : 0 ≤ c.slow
  mesh_pos : 0 < c.mesh
  axial_price : Price (p.fy (-p.geom)) c.axial
  axial_inv_price : Price (p.fy (-p.geom)) c.axial⁻¹
  fast_price : Price (p.fy (-(p.b' / 10))) c.fast
  fast_inv_price : Price (p.fy (-(p.b' / 10))) c.fast⁻¹
  slow_price : Price (p.fy (p.v 234.8)) c.slow
  slow_inv_price : Price (p.fy (-p.v 235.5)) c.slow⁻¹
  mesh_price : Price (p.fy p.meshCost) c.mesh
  fast_mesh : IntK (c.fast / c.mesh)
  slow_mesh : IntK (c.slow / c.mesh)

end Clk

/-- Parameters including a numerator/denominator for the arithmetic test. -/
structure Stage extends Params, Plane, Drift, Clk where
  P : K
  Q : K

namespace Stage

variable (s : Stage)

def frame : Frame := ⟨s.toPlane, s.toDrift, s.α⟩

def detune : K := s.Φ - s.P / s.Q

def test (i j m : K) : K :=
  2 * s.Q * (s.τ * (i * s.fast) + j * s.Ω) - m

/-- Valid setup for the junction.

The arithmetic in the last fields is an input from glider placement;
cf. ADS, "Placement of the stations". The homogeneous part gives
a power-scale detuning of the rotation number from a rational with
smaller power-scale denominator. The test with a nonzero vector of
fast and spin indices has a weak gap even at the rational. -/
structure Valid : Prop where
  frame : s.frame.Valid (s.fy s.geom)
  clk : s.toClk.Valid s.toParams
  int_P : IntK s.P
  int_Q : IntK s.Q
  Q_pos : 0 < s.Q
  bezout : ∃ a b, IntK a ∧ IntK b ∧ a * s.P + b * s.Q = 1
  Q_price : Price (s.fy (-s.ν)) s.Q
  Q_inv_price : Price (s.fy s.ν) s.Q⁻¹
  detune_ne : s.detune ≠ 0
  detune_price : Price (s.ny s.D₀) s.detune
  detune_inv_price : Price (s.ny (-s.D₀)) s.detune⁻¹
  gap (i j m : K) : IntK i → IntK j → IntK m → (i ≠ 0 ∨ j ≠ 0) →
    Price (s.fy (-(100 * s.b'))) i → Price (s.fy (-(100 * s.b'))) j →
    s.test i j m ≠ 0 ∧ Price (s.fy (-(3 * s.ν))) (s.test i j m)⁻¹

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
