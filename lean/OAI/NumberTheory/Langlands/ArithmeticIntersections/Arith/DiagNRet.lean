module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.EMeasuredRetract

/-!
# Diagonal neutral return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


/-- Neutral part of diagonal return. -/
class DiagNRet (R : Arith) [R.NeutralTensor] : Prop where
  ret {I : Type} {U : UFrame I} [U.CI] {S L : Arith} [Full S] [Trimmed S] {s : Map S L}
    {l : ALim U (fun _ => R) s} {m : Map R S} (d : Diagonal l.pass m) :
    d.strong.neutral.HasEMeasuredRetract

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
