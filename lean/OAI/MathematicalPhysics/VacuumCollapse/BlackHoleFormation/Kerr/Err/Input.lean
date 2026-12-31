module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Err
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ForgetP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Input bound on the base slice

Pointwise bounds on conormal derivatives of the error fields through
order `N`, with a weight degenerating towards scri on Weyl and the
Schouten slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.CEFE SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
variable {d : Drum}

def Input (e : Err d) (N : ℕ) (ε : Hy ℝ) : Prop :=
  ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 = 0) →
    Jet.Cap d.vec z N true e.a (ε * x z.val ^ (-0.5 : ℝ)) ∧
    Jet.Cap d.vec z N true e.w (ε * x z.val ^ (-1.5 : ℝ)) ∧
    Jet.Cap d.vec z N true ((Jet.const d.zone forgetP).ap e.a) ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
