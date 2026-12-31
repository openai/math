module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Shared

/-!
# Degree-one Weyl profiles

On each cylinder, the scale-adjusted curvature has a critical piece
`exp(-t) • H` beyond the Schwarzschild reference field. Rescaling along
a ray has made this piece homogeneous of degree one. One must account
for it explicitly: an energy estimate with a weight too close to one would
not give sufficient radial regularity at the *future* end.

The profile solves the flat Bianchi equations (no evolution equations
for the connection are needed at this order). The construction will
prescribe its middle component on past scri and produce both profiles
together, regular on the entire pair of cylinders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP Set
open scoped ContDiff ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

abbrev Crit := Pt → Fin 5 → ℂ

def Pt.Work (p : Pt) : Prop :=
  p.x ∈ Icc (0:ℝ) (7/5) ∧ p.q ≠ 0

namespace Crit

def grad (H : Crit) (p : Pt) (j : Fin 5) : Row :=
  D 1 (fun z => H z j) p

structure Good (H : Crit) : Prop where
  cd (p : Pt) : p.Work → ContDiffAt ℝ ∞ H p
  homog (p : Pt) : p.Work → ∀ r : ℝ, 0 < r → H (p.1, r • p.q) = H p
  stationary (p : Pt) : p.Work → ∀ j, H.grad p j 0 = 0
  radial (p : Pt) : p.Work → ∀ j : Fin 4,
    H.grad p j.castSucc 3 = H.grad p j.succ 1
  null (p : Pt) : p.Work → ∀ j : Fin 4,
    p.x * (1 - p.x/2) * H.grad p j.succ 3 +
    (j.val - (1:ℂ)) * (1 - p.x) * H p j.succ =
      H.grad p j.castSucc 2

/-- The leading-order transformation law on the seam. The two affine
null frames are swapped by time reversal, with factors −2 and −1/2. -/
def Flip (H K : Crit) : Prop :=
  ∀ p : Pt, p.q ≠ 0 → p.x = 1 → ∀ j : Fin 5,
    K p j = ((-2 : ℂ) ^ j.val / 4) * conj (H p j.rev)

end Crit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
