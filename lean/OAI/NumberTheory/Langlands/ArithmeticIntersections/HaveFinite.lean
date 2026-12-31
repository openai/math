module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Unadorned corollary of simultaneous realization -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

class HaveFinite : Prop where
  exists_glift (B : Base) [B.Valid] [Arith.HaveSun] :
    ∃ (N : Sky finiteKit B.R) (G : GLift N),
      G.Good ∧ ∀ A, N.gen.rate A = Real.log (Nat.card A)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
