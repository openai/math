module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy

/-!
# First-order systems on the AP domain

We use four real directions (`leg`), indexed 0=v, 1=horizontal E,
2=horizontal F, 3=w. No scale is included in the directions. The
coefficient domain is an open subset of the parameter-state space.
All coordinate dependence can be included in the parameter field.

A fixed positive energy form on the state space helps state symmetry
and the sign conditions on normals; the actual hyperbolic energy
corresponds to testing the principal symbol on a time covector, and
can vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def leg (p : Pt) : Fin 4 → Pt :=
  quad dv (0, horiz p.u) (0, Complex.I • horiz p.u) dw

/-- Principal matrices `A` and lower order term `F` (on the left). -/
structure Law (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dom : Set (P × E)
  A : Fin 4 → P × E → E →L[ℝ] E
  F : P × E → E
  H : E →L[ℝ] E →L[ℝ] ℝ

variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global spin equivariance. No requirement at the zero spinor. -/
def Covaries (R : ℂ → E →L[ℝ] E) (f : Pt → E) : Prop :=
  ∀ p : Pt, p.u ≠ 0 → ∀ c : ℂ, c ≠ 0 → f (p.turn c) = R c (f p)

namespace Law
open SmoothBranching

variable (S : Law P E)

/-- Residual of the law applied to a field s with parameters a. -/
def resid (a : Pt → P) (s : Pt → E) (p : Pt) : E :=
  (∑ i, S.A i (a p, s p) (fderiv ℝ s p (leg p i))) + S.F (a p, s p)

/-- Principal matrix conormal to a graph `w=f(v)` with slope d. -/
def graph (d : ℝ) (z : P × E) : E →L[ℝ] E :=
  S.A 3 z - d • S.A 0 z

/-- Graph conormal dw−d dv is a strict time direction. -/
def Timely (d : ℝ) (z : P × E) : Prop :=
  z ∈ S.dom ∧ ∀ v, v ≠ 0 → 0 < S.H (S.graph d z v) v

/-- Structural assumptions not tied to any particular time direction. -/
structure Sound [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop where
  op : IsOpen S.dom
  cd_A (i) : ContDiffOn ℝ ∞ (S.A i) S.dom
  cd_F : ContDiffOn ℝ ∞ S.F S.dom
  energy : PDE.IsEnergy S.H
  sym (i z) : z ∈ S.dom → PDE.IsSym S.H (S.A i z)

/-- Compatibility with the spin ansatz. It suffices to check on fields,
without separate identities for each coefficient. -/
structure Descends [NormedAddCommGroup P] [NormedSpace ℝ P]
    (R : ℂ → E →L[ℝ] E) (a : Pt → P) : Prop where
  inv : IsInv a
  cov (s : Pt → E) (p : Pt) (c : ℂ) :
    Covaries R s → p.u ≠ 0 → c ≠ 0 →
    (∀ q ∈ ({p, p.turn c} : Set Pt),
      ContDiffAt ℝ 1 a q ∧ ContDiffAt ℝ 1 s q ∧ (a q, s q) ∈ S.dom) →
    S.resid a s (p.turn c) = R c (S.resid a s p)

end Law

/-- Spin action, trivial under positive dilation of the spin frame. -/
structure SpinAction (R : ℂ → E →L[ℝ] E) : Prop where
  mul (c d : ℂ) : c ≠ 0 → d ≠ 0 → ∀ v, R (c * d) v = R c (R d v)
  radial (r : ℝ) : 0 < r → ∀ v, R r v = v
  cd (c) : c ≠ 0 → ContDiffAt ℝ ∞ R c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
