module

public import OAI.NumberTheory.Langlands.LocalSample
import OAI.Logic.Langlands.SampleProof
import OAI.NumberTheory.Langlands.LawProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure

namespace OAI.Logic.Langlands

open NumberTheory.Langlands

universe u

/-- Passage to evaluations as scalar models is available unconditionally. -/
public instance : EvalSampleKit.{u} := evalSampleKit

end OAI.Logic.Langlands
