module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SteadyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic

/-!
# A priori high-order bounds

Energy estimate in a rectangular box for the reduced system,
with boundary effects handled by assuming control on the sides.
There is no wall condition here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open CEFE Sweep Set Ultra
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

def box (L R : ℝ) : Set (V 4) := {x | x 0 ∈ Icc 0 L ∧ ‖sp x‖ ≤ R}

def residual (a : V 4 → TAlg) (u : V 4 → State) := Problem.resid {a} u

structure Input (L R T : Hy ℝ) (a : Hy (V 4 → TAlg)) (u : Hy (V 4 → State)) : Prop where
  length : Ev (L ∈ Icc 0 1)
  radius : Ev (R ∈ Icc 0 1)
  one_le : Ev (1 ≤ T)
  smooth (x : Hy (V 4)) : Ev (x ∈ box L R) →
    Ev (ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ u x)
  robust (x : Hy (V 4)) : Ev (x ∈ box L R) →
    ∃ m, Thread m 0 ∧ Near (𝓝 m) ((u x).cof (a x))
  low (x : Hy (V 4)) : Ev (x ∈ box L R) → JetAt .base 40 1 u x
  gauge (x : Hy (V 4)) : Ev (x ∈ box L R) → SteadyAt 51 T a x
  force (x : Hy (V 4)) : Ev (x ∈ box L R) → SteadyAt 50 T (residual a u) x
  lateral (x : Hy (V 4)) : Ev (x ∈ box L R) → Ev (‖sp x‖ = R) → SteadyAt 50 T u x
  initial (y : Hy (V 3)) : Ev (‖y‖ ≤ R) → SteadyAt 50 T (fun z => u (tx 0 z)) y

class API : Prop where
  tame {L R T : Hy ℝ} {a : Hy (V 4 → TAlg)} {u : Hy (V 4 → State)} :
    Input L R T a u → ∀ x : Hy (V 4), Ev (x ∈ box L R) → SteadyAt 40 T u x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame
