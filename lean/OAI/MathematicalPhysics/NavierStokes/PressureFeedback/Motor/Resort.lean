module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Patch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World

/-!
# Workspace agreement

Station motion meets symbol algebra; interface to the Canteen.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set PressureFeedback NonlinearStack
open Real (log)

variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

/-- Matched station and world. -/
structure Arena (d : ProbeBudget) (l : Pantry w) : Prop where
  patch : l.Patch d.eraLedger d.stars
  depth : ∀ t ∈ w.U, l.r t = if d.tier = .E then log (d.depth t) else 0
  q0 : l.q0 = 0
  tame : ∀ f, (∀ k, SymbolAlgebra.A.Indep k f) → l.tame f

/-- Compatibility for pricing and driving. -/
structure Matches (d : ProbeBudget) (s : Score w J) (l : Pantry w) :
    Prop extends Arena d l where
  score : s.OK
  d0 : s.d0 = 1
  start : w.start = d.launch
  core : w.U ×ˢ s.core ⊆ d.K
  inset : MovingDomain.Inset w.W s.core
  /-- For using relative kinematics in K: layers in cleared sectors only. -/
  vacuum : d.tier = .K → ∀ p ∈ w.U ×ˢ w.W, MovingDomain.curlY d.Y (MovingDomain.dot d.Y) p = 0

/-- A stress pair; the actual stress is close to the leader.
Logarithmic budgets. -/
structure Item (s : Score w J) (l : Pantry w) (A L : DifferentialLayer.Mat3 w.Sym)
    (price discount : ℝ) : Prop where
  loc : DifferentialLayer.MPred (s.stack.compactAt 0) A
  locL : DifferentialLayer.MPred (s.stack.compactAt 0) L
  cost : l.stock.S.B L price
  error : l.stock.S.B (A - L) discount

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
