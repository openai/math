module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- A piece of incoming null face. -/
def axisPart (v a b : ℝ) (Ω : Set Q) : Set Pt :=
  {p | p.v = v ∧ p.w ∈ Icc a b ∧ p.u ∈ Ω}

theorem FullAt.axisAt {e l s p} (h : FullAt e l s p) : AxisAt e l s p :=
  ⟨h.good, h.curv 3, h.a⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
