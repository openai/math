module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Gale

/-!
# From payment to rough solution

Interface to transfer from real compact packets to the twisted cylinder, with
the comparison waves on the cylinder as input (PRS III.G).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Storm

namespace Channel

def Per (T : ℝ) {E : Type*} (f : X → E) : Prop :=
  (Ground.curry f).Per Set.univ ∧ Function.Periodic (Ground.curry f) T

/-- Hypotheses outside the payment argument. -/
structure Link {I : Type} [Fintype I] (c : Channel I) (z : Hy ℂ) : Prop
    extends c.Rates, c.Mild where
  weight : Ev (Weight c.T c.R)
  perP : Ev (Per c.T c.P)
  perQ : Ev (Per c.T c.Q)
  perQ₀ : Ev (Per c.T c.Q₀)
  twist : Ev (1 ≤ ‖z‖)
  cost : ‖z‖ ≲[c.W.sub] 1
  gale : Gale c.W.K c.r c.T z c.R (Ground.curry c.Q) (Ground.curry c.Q₀)

end Channel

class API : Prop where
  rough {I : Type} [Fintype I] {c : Channel I} {z : Hy ℂ} :
    c.Link z → c.Criterion →
      Rough c.W.K c.T z c.r c.R (Ground.curry c.P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll
