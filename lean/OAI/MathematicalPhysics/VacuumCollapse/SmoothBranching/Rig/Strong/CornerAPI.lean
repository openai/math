module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.StrongAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Feel

/-!
# Corner checks

Assume a tune and a player as in `Solver`. For a fixed ideal profile and gate
budget, the corner theorem gives seed data once and for all. Then for any such
play, provided the tune is long enough (again one fixed threshold), we have:

* all the corner and fare checks in `Checks`, including signs over the whole
  dial box, and inversion and aperture necessity at zeros;
* if a cycle is tuned to zero residuals, also the concavity, deficit and
  partial fare estimates needed for the recurrence theorem.

See Nd–e. We use slightly different test equations; in particular the aiming
at apertures uses a transverse direction as an auxiliary unknown, and a
prescribed small derivative in the trimming equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open Ultra

/-- Corner theorem conclusion for given seed and threshold. -/
def CornerPlan (R : Profile.Long) (M : ℝ) (k : Seed) (A : ℝ) : Prop :=
  ∀ a : Hy Act,
    Ev a.Basic → Ev (a.Sounds (R.p a.s.L)) → Ev (a.M = M) → Ev (a.k = k) →
    Ev (A ≤ a.s.A) → Tempo a.s → Player.Style a.p a.s M a.g →
    Ev a.Fine ∧
      ∀ j : Hy Node, Ev (j ∈ a.s.c.nodes) → Ev (a.X.InTune j) →
        FeelCycle a.X j a.s.box

class CornerAPI : Prop where
  design (R : Profile.Long) (M : ℝ) (hM : 1 ≤ M) :
    ∃ k : Seed, k.Good ∧ ∃ A : ℝ, CornerPlan R M k A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
