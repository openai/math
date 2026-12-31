module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalCornerAPI.HorizontalCorner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Run
import OAI.NumberTheory.Langlands.TransverseWire

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
open ArithmeticIntersections FundamentalCurve Arith Law Transverse

variable
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI] [PortExtension]
  [HasWireRealizations.{0}] [HasWireExtensions.{0}]
  [BaseStrongAPI] [LargeBatteryAPI] [RichAPI]
  [WindAPI]

theorem horizontalCorner : HorizontalCornerAPI where
  hc {B} _ _ {_} _ _ _ _ {m} dense hs {c} w s old := by
    have k := Corner.basedAt dense s.exact
    let a := Corner.based k
    have e : a.wire = B.R.baseNeutrals := by
      change c.wire.seq _ = _
      rw [w, TFun.id_seq]
    have eq : a.wire.IsEquiv := e.symm ▸ B.R.baseNeutrals_equiv
    have sc : a.wire.Scales 1 := e.symm ▸ B.R.baseNeutrals_scales
    have emb := Corner.based_scales k s
    have h : OldSat a := Corner.based_oldSat k old
    have slot := slot_base dense hs
    have := richBase B
    have := retBase B
    have := hRich B.R
    have r := WindAPI.round B.R.based
    have live : (a.advance (Map.id_strong _)).Live := h.live (Map.id_strong _) slot
      (BaseStrongAPI.strong B).universal (BaseStrongAPI.strong B)
      inter_base emb sc eq r r (Primitive.refl _)
    exact live.unary
      (eq.seq ((AF.IsEquiv.id _).of_iso
        (Map.Strong.neutralIdTI _).symm.toAI))
      (sc.seq_one (Corner.advance_neutral _))
      (Corner.advance_emb _ _ emb)
      (slot_id B) slot inter_base

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
