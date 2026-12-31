module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimFactorProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

-- via realization of visible cuts
instance TrimStrict.proved : TrimStrict := by
  let := HasWireExtensions.proved.{0}
  let := tensorRealization.{0}
  constructor
  intro L _
  obtain ⟨T,s,b,e,hc,hd⟩ := Trim.realize_visible L (fun e => e.inv)
  exact ⟨T,s,b,e,(s.rationalSurj e).strong,(s.rationalSurj e).cutExact.coherent,hd⟩

-- via tensor factorization criterion by density
instance TrimFactorAPI.proved : TrimFactorAPI := by
  exact Trim.factor_proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
