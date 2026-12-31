module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition


namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField.SeparatedParameters

namespace Ex

-- Tiny exponents, listed to show relative sizes.
abbrev e : ℝ := 1e-7
abbrev d0 : ℝ := 1e-13
abbrev b : ℝ := 1e-19
abbrev g : ℝ := 1e-43
abbrev dd : ℝ := 1e-49
abbrev w : ℝ := 1e-55
abbrev c : ℝ := 1e-61
abbrev d : ℝ := 1e-67

-- Intermediate: between b and g.
abbrev x : ℝ := c + 1e-25

-- Waves (see Params)
abbrev T : ℝ := 1
abbrev K : ℝ := 0.14
abbrev hM : ℝ := -0.42
abbrev A : ℝ := -0.43
abbrev eps : ℝ := -0.15
abbrev delta : ℝ := -0.285
abbrev D : ℝ := d0
abbrev J : ℝ := g
abbrev kd : ℝ := dd
abbrev L : ℝ := 0.14 + b / 2
abbrev Bd : ℝ := 0.14 + b / 4
abbrev Ad : ℝ := (Bd - 1) / 2
abbrev U : ℝ := Bd - 1
abbrev W : ℝ := w

-- Envelopes (see Params)
abbrev X : ℝ := x
abbrev C : ℝ := c
abbrev Y : ℝ := d
abbrev rho : ℝ := -c
abbrev sig : ℝ := -1 + 100 * g
abbrev Om : ℝ := -0.288
abbrev Bf : ℝ := 0.14 + 0.65 * b
abbrev B : ℝ := 0.14 + 0.75 * b
abbrev Bs : ℝ := 0.14 + 0.8 * b
abbrev Bc : ℝ := 0.14 + b

-- More scales (see Params)
abbrev H : ℝ := 1e12
abbrev S : ℝ := 4e12
abbrev Qcut : ℝ := 1e16
abbrev s1 : ℝ := 1e20
abbrev P : ℝ := 1e24
abbrev L0 : ℝ := 1e30
abbrev eta : ℝ := -1e107

/-- Zoom exponent (so β, exponent of T relative to n, is 10^(-100)). -/
abbrev N : ℝ := 1e100

variable [p : Params]

/-- Aperture exponent (base n), A19.1 d; see also `Rc`. -/
abbrev ap := p.S 220

/-- Side gap exponent (base n). -/
abbrev side := p.S 1040

abbrev Rc := N * ap

/-- Matching degree (one third the cap order). -/
abbrev port := 2 * p.K 1055

/-- Half cap order. -/
abbrev cap := 3 * p.K 1055

end Ex

/-- Jet degree parameters for layer construction. -/
class Capacity where
  /-- Degree of the prescribed velocity jet. -/
  degree : ℕ
  /-- Additional probe degree available as auxiliary lines. -/
  extra : ℕ := 0

export Capacity (degree)

namespace Capacity

/-- For two-way matching. In particular, a protective cap can be
commissioned using extra lines and invisible through matching degree.
For even higher ports for downstream use, see `highPort`. -/
class PortLaw [Params] [Capacity] : Prop where
  degree_eq : degree = Ex.port
  extra_ge : Ex.cap ≤ extra

end Capacity
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
