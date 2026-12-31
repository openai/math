module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Residual
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem

/-! # Graded covariance of face constraints -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Change

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

public section

variable {g : Grade} {e e' : ℝ} {l l' : Pt → ℝ} {s s' : Pt → State} {p p' : Pt}
variable (C : g.Change e e' l l' s s' p p')
include C

lemma axis (h : AxisAt e l s p) : AxisAt e' l' s' p' where
  good := C.good.mpr h.good
  curv j := C.F_zero (h.curv j)
  a j hj := (C.A_weight j).zero_of_left (h.a j hj)

lemma scri (h : ScriAt e l s p) : ScriAt e' l' s' p' where
  good := C.good.mpr h.good
  curv i j hi hj := C.F_zero (h.curv i j hi hj)
  b j hj := (C.B_weight j).zero_of_left (h.b j hj)
  gauge := (C.point.z C.depth 0).zero_of_left h.gauge

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Change
