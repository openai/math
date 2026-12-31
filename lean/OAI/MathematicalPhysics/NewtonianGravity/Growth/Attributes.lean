module

public import Lean.LabelAttribute
public meta import Lean.LabelAttribute

/-! # Extension attributes for `growth` -/

public meta section
namespace OAI.MathematicalPhysics.NewtonianGravity.Growth

register_label_attr growth_iff

/-- A lemma saying a growth predicate pulls back along filter maps. -/
register_label_attr growth_comp

/-- A `Tendsto` lemma for an automatic filter projection used by `growth` (e.g. `wide_fst`). -/
register_label_attr growth_filter

end OAI.MathematicalPhysics.NewtonianGravity.Growth
