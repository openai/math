module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-! # Passing access to a ranked category -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog

variable [LMS.RevalueAPI.{0}]

def BuildsCat (c : Catalog) (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] : Prop :=
  ∃ (R : Arith) (_ : R.Full) (v : R.Place) (e : v.Eval) (F : TFun C R.N),
    F.Exact ∧ (∀ X, len R.N (F X) = len C X) ∧
      e.system.Pure ∧ c.Won e.system

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog
