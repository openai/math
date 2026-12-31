module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SectorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix

/-!
# Negative pin line and evaluation lower depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve

class KnobDepthAPI : Prop extends KnobSectorAPI where
  lower {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] (X : B.R.Bundle) (p : Pin) (hp : 0 ≤ p)
    (i : Option Nat.Primes) (e : (B.compact i).Eval) :
    e.Lower (X.shadow ((-pinLine B p).form +ᵥ X.form)) (p.asEval e)

end OAI.NumberTheory.Langlands.BlochKato.TP
