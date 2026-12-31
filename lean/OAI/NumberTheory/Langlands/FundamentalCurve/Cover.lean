module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tube
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Bar
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Inertia
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites _root_.CategoryTheory

attribute [local instance] HaveCurve.proved

theorem HaveUnarySimple.proved : HaveUnarySimple := by
  intro B _ _ T _ _
  exact T.simple_top

theorem HaveOverSimple.proved : HaveOverSimple := by
  intro B _ _ T _ _
  let L : T.Level := Tower.Level.full
  exact Game.Tubing.over L.game L.operators (HaveUnarySimple.proved B T)

theorem HaveCoverClauses.proved : HaveCoverClauses := by
  intro B _ _ T _ _
  refine ⟨fun i => (T.zfCover i).universal (HaveOverSimple.proved B T),
    fun _ => T.commonCurve.running_laws _, ?_⟩
  let L : T.Level := Tower.Level.full
  obtain ⟨_,c,_,u⟩ := (inferInstance : L.CurveFacts)
  exact c.inertias true (u true true)

end OAI.NumberTheory.Langlands.FundamentalCurve
