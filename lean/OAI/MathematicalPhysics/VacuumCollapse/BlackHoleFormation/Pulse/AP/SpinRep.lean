module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Splitting a spin bundle -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

/-- Smooth representation of frame changes. -/
structure SpinRep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : ℂ → E →L[ℝ] E
  one : ∀ x, act 1 x = x
  mul : ∀ {c d : ℂ}, c ≠ 0 → d ≠ 0 → ∀ x, act (c*d) x = act c (act d x)
  cd : ∀ c, c ≠ 0 → ContDiffAt ℝ ∞ act c

namespace SpinRep

/- Two chart gauges, normalized on their support so that `qsq ((gauge i u)⁻¹ • u) = 1`.
A square partition of unity is used for splitting T,S. -/

def coord (i : Bool) (u : Q) : ℂ := if i then u.2 else u.1

def gauge (i : Bool) (u : Q) : ℂ :=
  (√(qsq u / Complex.normSq (coord i u))) • coord i u

def bump (i : Bool) (u : Q) : ℝ :=
  expNegInvGlue (Complex.normSq (coord i u) / qsq u - 1/4)

def weight (i : Bool) (u : Q) : ℝ :=
  bump i u / √(bump false u ^ 2 + bump true u ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : SpinRep E)

def column (i : Bool) (u : Q) : E →L[ℝ] E :=
  weight i u • R.act (gauge i u)

def row (i : Bool) (u : Q) : E →L[ℝ] E :=
  weight i u • R.act ((gauge i u)⁻¹)

/-- Recover equivariant fiber data from a pair of ordinary data. -/
def T (u : Q) : E × E →L[ℝ] E :=
  (R.column false u).comp (.fst _ _ _) + (R.column true u).comp (.snd _ _ _)

/-- Encode equivariant fiber data by a pair of ordinary data. -/
def S (u : Q) : E →L[ℝ] E × E :=
  (R.row false u).prod (R.row true u)

def sample (i : Bool) (f : Q → E) (u : Q) : E :=
  weight i u ^ 2 • R.act (gauge i u) (f ((gauge i u)⁻¹ • u))

/-- Equivariant projection, sampling f at up to two unit spinors above the same angle. -/
def proj (f : Q → E) (u : Q) : E :=
  R.sample false f u + R.sample true f u

end SpinRep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
