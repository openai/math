module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Physical interpretation: the metric

In ordinary (un-stretched) AP gauge we use the same Cartesian chart as
for Kerr: `Kerr.polar v w n` at advanced time v, depth w < 2 (inverse
affine radius), angle n.

The conformal factor is w and the conformal metric is `cg l s`.
The null coframe y, x, z (with z depending on the choice of spin frame)
paired with actual vectors: `yval`, `xval`, `zval`. Conformal
metric −2 y x + 2 z z̄.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Kerr (polar x ang)
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Spin frames → Cartesian points. -/
def event (p : Pt) : V 4 := polar p.v p.w (n p.u)

/-- Vector in the direction of increasing w. -/
def depthVec (z : V 4) : V 4 := tx 0 (-ang z)

/-- Vector at p's Cartesian point, in the AP vector-component convention. -/
def vrow (p : Pt) (ξ : V 4) : Row :=
  let β := dyad p.u (sp ξ) / (2 - p.w : ℝ)
  quad (ξ 0) β (conj β) (-(n p.u ⬝ᵥ sp ξ))

def yval (l : ℝ) (ξ : V 4) : ℝ := l * ξ 0
def xval (s : State) (p : Pt) (ξ : V 4) : ℝ := (pair (s.x p.w) (vrow p ξ)).re
def zval (s : State) (p : Pt) (ξ : V 4) : ℂ := pair (s.z p.w) (vrow p ξ)

def gval (l : ℝ) (s : State) (p : Pt) (ξ η : V 4) : ℝ :=
  -(yval l ξ * xval s p η + xval s p ξ * yval l η) +
  2 * (zval s p ξ * conj (zval s p η)).re

def gmat (l : ℝ) (s : State) (p : Pt) : Mat 4 4 :=
  Matrix.of fun i j => gval l s p (Pi.single i 1) (Pi.single j 1)

/-- Arbitrary lift in the chart; don't differentiate this. -/
def liftPt (z : V 4) : Pt :=
  ((z 0, x z), Classical.epsilon fun u => u ≠ 0 ∧ n u = ang z)

/-- Future time orientation by increasing v on timelike vectors. -/
def oriented (g : V 4 → Mat 4 4) : Lor (flat 4) :=
  ⟨fun z => ⟨g z, fun ξ => bil (g z) ξ ξ < 0 ∧ 0 < ξ 0⟩⟩

variable (l : Pt → ℝ) (s : Pt → State)

/-- Conformal metric in Cartesian coords. -/
def cg (z : V 4) : Mat 4 4 :=
  let p := liftPt z
  gmat (l p) (s p) p

/-- Physical metric. -/
def pg (z : V 4) : Mat 4 4 := (x z)⁻¹ ^ 2 • cg l s z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
