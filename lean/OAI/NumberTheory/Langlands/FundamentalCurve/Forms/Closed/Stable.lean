module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StValid
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition

/-!
# Stable spaces and their first laws at levels
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Closed

open Tower.Level

attribute [local instance]
  HavePricing.proved HaveManyScalars.proved HaveSupply.proved HaveWireTransition.proved

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

theorem priced (L : T.Level) [L.CoreScores] [L.Running] : L.opMeter.Priced := by
  have := CoreScores.play (L := L)
  have := HaveSupply.pencils B
  exact L.frame_good.pricedEngine L.engine_valid

variable [Points B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k]

@[scoped instance] theorem stable (L : T.Level) [L.CoreScores] [L.Running] : L.Stable := by
  have := CoreScores.play (L := L)
  exact L.stable_of (priced L) (fun _ => L.frame_good.pricedWire (priced L))

@[scoped instance] theorem coherentSt [T.Valid] [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Running] :
    T.CoherentSt := by
  exact coherentSt_of (fun L => priced L) fun h =>
    ⟨fun hf => wireRat_mono h hf,fun z _ _ _ hf => arrowTr_mono h hf z⟩
