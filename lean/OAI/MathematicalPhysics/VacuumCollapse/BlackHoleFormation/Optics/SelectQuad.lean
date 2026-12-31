module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectInput
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

/-!
# Secant comparisons of runs

When the family of slabs respects quadruple smoothness, we can ask not only
continuity but also smoothness of thresholds as steering varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Take a pair of secants of the parameter box, based near the same parameter,
with the same scaled increment to leading order for both secants (`Quad.Smooth`).
Evaluating runs on these secants, at any fixed slab point, gives the same
property (the limit of scaled metric increment doesn't distinguish secants). -/
def SmoothRun (Rs : Hy (Bool → Run)) : Prop :=
  ∀ (θ : Quad) (w : Hy (Four → ℝ × V 3)),
    θ.Smooth w → (∀ a, Ev (w a ∈ box 3)) →
    ∀ z ∈ Kerr.InSlab, θ.Smooth (fun a => (Rs a.1).g (w a) z)

/-- Smoothness for members of a converging net of runs, even when different
runs are used on the two secants. -/
structure RegularRun {ι : Type} (k : ℕ) (l : Filter ι) (R : ι → Run) (R₀ : Run) : Prop where
  close : ∀ η > 0, ∀ᶠ i in l, (R i).CloseTo k R₀ η
  smooth (s : Hy (Bool → ι)) : (∀ i, Near l (s i)) → SmoothRun (fun i => R (s i))

/-- Smoothness requirement for an individual run. -/
def Run.Solo (R : Run) := SmoothRun (fun _ => R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
