module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-!
# Using a single sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

/-- Results at all levels for the sample and its horizontal cuts. -/
class LevelSampleAPI : Prop where
  horizon {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) : L.sample.IsHorizon 1
  system {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) : L.sample.D = L.D
  selected {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) (γ : ReturnGerm B.P) : γ.Selected L.sample
  theta {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L M : T.Level} (h : L ≤ M) (γ : ReturnGerm B.P) :
    TimeGroup.map (Tower.Level.projOfLE h) (γ.theta M.sample) = γ.theta L.sample

namespace Tower.Level

variable [LevelSampleAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  (L : T.Level)

theorem horizon : L.sample.IsHorizon 1 := LevelSampleAPI.horizon L

theorem sample_D [B.R.NeutralTensor] : L.sample.D = L.D := LevelSampleAPI.system L

theorem selected (γ : ReturnGerm B.P) : γ.Selected L.sample := LevelSampleAPI.selected L γ

theorem theta (γ : ReturnGerm B.P) :
    TimeGroup.map L.proj (γ.theta T.sample) = γ.theta L.sample :=
  LevelSampleAPI.theta (L.le_full) γ

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve
