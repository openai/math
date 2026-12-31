module

public import OAI.NumberTheory.Langlands.BlochKato.SR.RoyaltiesUpper
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReelClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProducerClosure
import OAI.NumberTheory.Langlands.BlochKato.SR.WriterClosure
import OAI.NumberTheory.Langlands.BlochKato.SR.Navigation
import OAI.NumberTheory.Langlands.BlochKato.HS.Playback
import OAI.NumberTheory.Langlands.BlochKato.Theater.ShowingClosure

/-! # Record royalties on any tower -/

public section

open scoped OAI.NumberTheory.Langlands.Period.Canonical OAI.NumberTheory.Langlands.LocalWD.Canonical

namespace OAI.NumberTheory.Langlands.BlochKato

attribute [local instance] _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine AnalyticOrders.proved HS.traceAPI

theorem SR.Contract.proved {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    SR.Contract T.K := by
  obtain ⟨S,rdy,-⟩ := T.exists_play
  obtain ⟨O⟩ := (inferInstance : Nonempty (Origins T.K))
  exact SR.contract SR.reprise SR.navigation rdy.records
    (Theater.showing T O S rdy) T.channel_producer

theorem SR.Royalties.proved {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    SR.Royalties T.K := by
  exact (SR.Contract.proved T).royalties

end OAI.NumberTheory.Langlands.BlochKato
