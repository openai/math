module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
public import OAI.NumberTheory.Langlands.DiffLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Preservation and pair law of airy flags. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FundamentalCurve Filter
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}

namespace Audition
open ProbabilityTheory
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable (A : Audition S L R)

structure Air : Prop where
  pair {D : WireSys B.R.N} [D.Complete] [D.Independent]
      {w} {M : Lab finiteKit} {x y : D.Flag (A.wire (R w M))} :
    A.airy D w x → A.airy D w y →
      x.diffLaw y = gaussianReal 0 ((dist x y)^2).toNNReal
  spec {D D' : WireSys B.R.N} [D.Complete] [D.Independent] [D'.Complete] [D'.Independent]
      {w} {M : Lab finiteKit} {x : D.Flag (A.wire (R w M))} :
    A.airy D w x → ∀ f : D.Spec D', A.airy D' w (f.flag x)
  echo {D D' : WireSys B.R.N} [D.Complete] [D.Independent] [D'.Complete] [D'.Independent]
      {w} {M : Lab finiteKit} {x : D.Flag (A.wire (R w M))}
      {I : Type} {l : Filter I} [CountableInterFilter l] :
    A.airy D w x → ∀ f : D.Echo D' l, ∀ᶠ i in l, A.airy D' w (f.flag x i)

end Audition
end OAI.NumberTheory.Langlands.ArithmeticShtukas
