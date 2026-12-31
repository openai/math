module

public import OAI.NumberTheory.Langlands.LabelFamily.Oversized
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit

/-! # Oversized ordinary label kit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-- All internal labels, no cardinality restriction. Depends only on the ultrafilter. -/
abbrev wide (F : OrdFrame) : LabelKit := F.labScale.family.oversized.kit

/-- Inclusion of finite-rate labels. -/
abbrev enlarge (F : OrdFrame) : KitFun F.kit F.wide := F.labScale.family.enlarge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
