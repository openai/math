module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.StageGerm
import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.StageProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveWindowCore.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

public theorem StageGerm.proved : StageGerm := by
  exact @stageGerm ActiveWindowCore.proved HaveDiagActual.proved
    HaveAtlas.proved PersistenceAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
