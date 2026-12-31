module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Clothe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Live
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Advance
import OAI.NumberTheory.Langlands.LawReverse

/-! Unary RC using the live condition (active arithmetic = based old). -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections FundamentalCurve Arith Law

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {m : T.unary.Model} (s : OldSeat m)

theorem basedAt : s.corner.BasedAt :=
  Corner.basedAt m.dense s.scales.exact

abbrev base : Corner B.R.based m.wire :=
  Corner.based s.basedAt

theorem base_scales : s.base.emb.Scales 1 :=
  Corner.based_scales s.basedAt s.scales

theorem base_wire : s.base.wire = B.R.baseNeutrals :=
  TFun.id_seq _

theorem base_wire_equiv : s.base.wire.IsEquiv := by
  rw [base_wire]
  exact B.R.baseNeutrals_equiv

theorem base_wire_scales : s.base.wire.Scales 1 := by
  rw [base_wire]
  exact B.R.baseNeutrals_scales

theorem base_oldSat [B.Valid] [T.Valid] [GeometryAPI] :
    OldSat s.base :=
  Corner.based_oldSat _ (GeometryAPI.sat s)

variable [HasWireExtensions.{0}] [PortCriterion]

theorem base_external (ext : B.R.based.nGenT.External) :
    (m.wire.seq s.base.emb).External :=
  ((TFun.external_equiv s.base_wire_equiv s.base_wire_scales).seq ext).iso
    s.base.iso.symm.toAI

theorem base_emb_external (ext : B.R.based.nGenT.External) (hc : m.wire.HC) :
    s.base.emb.External :=
  hc.external (s.base_external ext)

theorem m_external (ext : B.R.based.nGenT.External) : m.wire.External := by
  obtain ⟨u⟩ : Nonempty (OldSeat m) := inferInstance
  exact (u.base_external ext).of_seq u.base_scales

variable [CaptureAPI] [RankGenerationAPI] [EnvelopeAPI] [Calc] [PortExtension]

theorem unary
    (live : (s.base.advance (Map.id_strong _)).Live)
    (sn : Slot (.id B.R.N)) (sm : Slot m.wire)
    (inter : CountableInterFilter (batteryFilter (len B.R.N))) :
    m.wire.HC :=
  live.unary
    (s.base_wire_equiv.seq ((AF.IsEquiv.id _).of_iso
      (Map.Strong.neutralIdTI _).symm.toAI))
    (s.base_wire_scales.seq_one (Corner.advance_neutral _))
    (Corner.advance_emb _ _ s.base_scales)
    sn sm inter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
