module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections
variable {R : Arith}

abbrev arre (X : R.B) : R.Bundle := X

lemma gen_short (s : Scalar R) : SendsShort s.target R.gen := by
  intro X Y Z f g h
  exact (R.exact h).of_iso _ _ _ (R.genericIso.natural f) (R.genericIso.natural g)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
