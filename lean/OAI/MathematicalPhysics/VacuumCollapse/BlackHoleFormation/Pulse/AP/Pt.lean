module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Base

/-!
# Power pullbacks at past null infinity

To measure convergence towards a high-order field, we can first pull back
by `w=x^m` for some (large, even) m. Convergence after this change of
variables is still quite strong: for instance it detects traces at scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt

set_option autoImplicit false

@[expose] public section

noncomputable def power (m : ℕ) (p : Pt) : Pt :=
  ((p.v, p.w ^ m), p.u)

@[simp] lemma power_v (m : ℕ) (p : Pt) : (p.power m).v = p.v := rfl

@[simp] lemma power_w (m : ℕ) (p : Pt) : (p.power m).w = p.w ^ m := rfl

@[simp] lemma power_u (m : ℕ) (p : Pt) : (p.power m).u = p.u := rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt
