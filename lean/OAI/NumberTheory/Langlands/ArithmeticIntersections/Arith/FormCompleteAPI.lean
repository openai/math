module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Completeness on forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class FormCompleteAPI : Prop where
  limit {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L} :
    ALim U R s → [U.CI] → FormComplete T
  ec {R : Arith} {Λ} : EC R Λ → FormComplete R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
