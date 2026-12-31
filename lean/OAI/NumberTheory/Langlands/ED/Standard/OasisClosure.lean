module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
public import OAI.NumberTheory.Langlands.ED.Standard.LanternClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Wellspring
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

public section
namespace OAI.NumberTheory.Langlands.ED.Standard
open ArithmeticIntersections Arith FundamentalCurve.Oasis

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)}

theorem fountain
    (p : Passage U R S) (v : ∀ i, (s i).Valid) : Fountain p s := by
  have := p.coherent_src
  exact wellspring p v

end OAI.NumberTheory.Langlands.ED.Standard
