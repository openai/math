module

public import OAI.NumberTheory.Langlands.EN.HeatGrade
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.EN.HeatGradeProof

namespace OAI.NumberTheory.Langlands.EN

public theorem heatGrade : HeatGrade :=
  letI := emHeatTheorem
  heatGradeProof

end OAI.NumberTheory.Langlands.EN
