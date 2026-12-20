module
public import OAI.NumberTheory.BSD.C10.Match.CapEnds
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Endpoint support on a rank germ

This packages endpoint properties for the interval rank germ and
associated penalties varying the matrix parameter.
-/

public section
namespace OAI.NumberTheory.BSD.C10
open Filter
open scoped Topology Matrix.Norms.Frobenius

variable {I : Idx} {Ω : Sample} {e : Engine} {E : e.External}

/-- Template endpoint properties near zero.
Addressing the raw (uncentered) penalties here.
In context the germ `m` will be continuously differentiable,
but we don't assume this in the predicate. -/
structure XStage.Caps (s : XStage I Ω) (m : QHerm I → ℝ)
    (K T : Formula e s.cfg E) : Prop where
  le : K ≤ T
  rank : ∀ᶠ Z in 𝓝 0, m Z = s.rho Z T - s.rho Z K
  top : ∀ᶠ Z in 𝓝 0, s.rho Z T = s.rho 0 T
  cap : ∀ᶠ Z in 𝓝 0, ∀ x, CapEnds (s.rho Z) (s.W Z x) K T
    (fderiv ℝ m Z (QHerm.rankOne x)) (e.a * ‖x‖ ^ 2)

end OAI.NumberTheory.BSD.C10
