module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs

/-!
# Robust low-level propagation: interface

For shock waves with mild potential, weak-null solutions remain so and
their microlocal energy propagates as for the smoother reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open Set WJ Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Core

variable {I : Type} [Fintype I]

/-- Also allow uniform closeness without specifying a scale. -/
def MildClose (T : ℝ) (P₀ : V 4 → LC I ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  (∃ s, ShockBC s (slab T) P₀ P) ∨
  (∀ x : Hy (V 4), Ev (x ∈ slab T) → ‖P x - P₀ x‖ ≺ 1 ∧
    ‖grad (fun y => (P y).a) x - grad (fun y => (P₀ y).a) x‖ ≺ 1)

def onePeriod (T : ℝ) (P : V 4 → LC I ℝ) :=
  He.period T 1 (instant fun t => (medium P t).trueGen)

end Core

open Core in
class RobustAPI : Prop where
  low : ∀ {I : Type} [Fintype I] {T : ℝ} {P₀ : V 4 → LC I ℝ}
    {P : Hy (V 4 → LC I ℝ)},
    0 < T → Regular 1 T P₀ → Ev (Regular 100000 T P) →
    MildClose T P₀ P →
    Priced .base T P ∧
      (Ground.curry P - Ground.curry P₀) ≺₀g[Ground.WS 0 0 (Icc 0 T)] 1
  near : ∀ {I : Type} [Fintype I] [DecidableEq I] {T : ℝ} {P₀ : V 4 → LC I ℝ}
    {P : Hy (V 4 → LC I ℝ)},
    1 ≤ T → Regular 1 T P₀ → Ev (Regular 100000 T P) →
    MildClose T P₀ P → He.Regular T (medium P₀) →
    He.NearWave T (medium P₀) (onePeriod T P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
