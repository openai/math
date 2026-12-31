module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

/-- Sobolev scale on the whole torus. -/
abbrev tor (d : ℕ) : HScale (D d) := HScale.seq wt Neg.neg one_le_wt neg_neg wt_neg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
