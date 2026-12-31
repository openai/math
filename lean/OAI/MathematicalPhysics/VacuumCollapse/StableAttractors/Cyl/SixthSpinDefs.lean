module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Frame transition angle

Preliminaries in `Spin`; transformation law. Used also for comparing screens in the wedge.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set Filter Topology

/-- Pair of Gram axes. -/
def screenPair (g : Mat 4) (p : X 3) : Fin 2 → X 4 :=
  ![screenY g p, screenZ g p]

/-- Screen transition matrix. Here g is the target metric, J the
Jacobian of a chart map from the source chart to target, p the source
spatial momentum and q the target spatial momentum. For a common ray,
this matrix takes source screen coordinates to target ones. -/
def twist (g J : Mat 4) (p q : X 3) : Mat 2 :=
  fun i j => g.bil (screenPair g q i) (J.mv (screenPair (g.pull J) p j))

/-- Twist angle of target-relative rotation of source axes.
Smooth branch near identity. Spin transformation:

`λ * spin(target) = spin(source) + (d twistAngle / dt)_source`, where
`λ = d target time / d source time`. See `spin_pull`.
-/
def twistAngle (M : Mat 2) : ℝ :=
  2 * Real.arctan (M 1 0 / (1 + M 0 0))

/-- Open conditions on transition: matching orientation, in branch. -/
structure TwistOK (M : Mat 2) : Prop where
  pos : 0 < M.det
  cos : -1 < M 0 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
