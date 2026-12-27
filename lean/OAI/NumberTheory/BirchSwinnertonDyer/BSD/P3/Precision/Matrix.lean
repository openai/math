module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.MatrixPi

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps

/-!
# Feasible body of a matrix

Not including added padding ball.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X : Ban 𝕜 P}
variable {m n : Type} [Finite m] [Finite n]

/-- Feasible body in X from the i-th coordinate of solutions to
`A x = 0` with tolerance r. -/
def feasibleMat (A : Matrix n m (End X)) (i : m) (r : ℝ) : X.obj.Part :=
  feasible (Ban.π _ i) (Ban.matrixPi A) r

variable (A : Matrix n m (End X)) (i : m)

theorem feasibleMat_le (r : ℝ) : feasibleMat A i r ≤ X.ball 1 := by
  rw [feasibleMat, feasible, Part.image_le_iff_le_preimage]
  refine inf_le_left.trans ?_
  intro U x hx
  exact (Ban.pi_ball _ _ x).mp hx i

theorem feasibleMat_mono : Monotone (feasibleMat A i) := by
  intro r s hr
  rw [feasibleMat, feasibleMat, feasible, feasible]
  exact Part.image_mono _ (inf_le_inf le_rfl
    (Part.preimage_mono _ ((X.pow n).gauge.ball_mono hr)))

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
