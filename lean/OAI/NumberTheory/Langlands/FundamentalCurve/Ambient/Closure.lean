module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Inputs
import OAI.NumberTheory.Langlands.FundamentalCurve.Cover
import OAI.NumberTheory.Langlands.FundamentalCurve.Full
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
variable [SecondCountableTopology T.K]
open Tower.Level

attribute [local instance]
  EnoughCurve.proved HaveScalarClosure.proved

theorem atFull [(full (T := T)).CompactLaws] : At T full := by
  exact atFull_of T (HaveUnarySimple.proved B T)

theorem chord (L : T.Level) [L.CompactLaws] :
    Chord L.ground L.stack L.stackTurn L.onStack := by
  exact chord_of T L

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
