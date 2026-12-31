module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Skew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FiniteLawInduction
import OAI.NumberTheory.Langlands.Law.Step

/-! Separate entry points for the two RC conclusions. Both relative to
geometry and arithmetic passage+solver hypotheses. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve Arith Law Transverse

variable [HasWireExtensions.{0}] [PortCriterion]

theorem horizontal
    [LegAPI] [GeometryAPI] [CaptureAPI] [RankGenerationAPI] [EnvelopeAPI] [Calc]
    [PortExtension] [BaseStrongAPI] [LargeBatteryAPI] :
    HorizontalAPI where
  hc {B} _ _ _ _ m := by
    obtain ⟨o⟩ : Nonempty (OldSeat m) := inferInstance
    exact o.unary (LegAPI.stay o o.base_oldSat).2 (slot_id B) (slot_unary m) inter_base
  external m := by
    obtain ⟨o⟩ : Nonempty (OldSeat m) := inferInstance
    exact OldSeat.m_external (LegAPI.stay o o.base_oldSat).1
  scales := Tower.scales_unary

class DockAPI : Prop where
  price (B : Base) [B.Valid] [B.R.NeutralTensor] : B.R.Pricing
  degree {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.D.ScalesDegree ∧ T.D.sub.CodesDense

variable [HorizontalAPI]

theorem relative [LegAPI] [GeometryAPI] [DockAPI] : RelativeAPI where
  exists_room := by
    intro _ B _ _ T _ I m U _
    obtain ⟨o⟩ : Nonempty (OldSeat m) := inferInstance
    have ext := o.base_emb_external (LegAPI.stay o o.base_oldSat).1 (HorizontalAPI.hc m)
    obtain ⟨v⟩ := LegAPI.visit o o.base_oldSat U
    obtain ⟨_,mild⟩ := o.base.exists_mild v.strong v.diag v.place v.equiv v.ext
    exact OldSeat.room (DockAPI.degree T).1 (DockAPI.degree T).2
      (DockAPI.price B) ext mild v.live v.cofinal

theorem finiteLaw [RelativeAPI] [CaptureAPI] [RankGenerationAPI] [PortExtension] [Calc]
    [HasWireRealizations.{0}] [BaseStrongAPI] [LargeBatteryAPI] [ProductLawsAPI] :
    FiniteLawAPI where
  external := by
    intro _ B _ _ T _ I J _ U k m z h s hp
    have := seats (T := T)
    exact placement (fun V => step_realizable _) h hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
