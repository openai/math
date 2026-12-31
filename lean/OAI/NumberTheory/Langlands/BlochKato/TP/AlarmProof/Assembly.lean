module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Alarm
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.ReadAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PinReverse
import OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof.Detection

/-! # Alarm soundness -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
open ArithmeticIntersections FundamentalCurve Tower Level

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

private lemma dial [HaveLevelContact] [PinReadAPI] : Dial T := by
  constructor
  · intro p i e
    obtain ⟨q, h⟩ := (Pole.Fits.eventually (Pole.pin T.K p : Pole T.K)).exists
    obtain ⟨F, _, hp⟩ := h.pin
    change p.Through F at hp
    rw [(PinReadAPI.read T).eval (artin T F).le_full hp, CompactPt.sector_full]
    exact hp.down_pinPoint _
  · rintro q p ⟨F, h, hp⟩ i e a
    have le : artin T F ≤ lie q := h
    rw [(PinReadAPI.read T).date le hp,
      ← restrict_compactPt (lie q).le_full _ _]
    have hact := restrictCompactPt_smul (lie q).le_full a ((full : T.Level).compactPt i e)
    change _ = TimeGroup.map q.proj a • _ at hact
    rw [← hact, CompactPt.sector_of_full]
    exact hp.down_pinPoint _

public lemma assemble [HaveContactGuard] [PinReadAPI] [KnobDepthAPI]
    [HaveGuardDescent] [HavePinReverse] [B.R.PrefixKit] [B.R.TotalOnKit]
    [PriorAPI] {R : Rates T.K} (e : T.EdgeCosts R) : Alarm R :=
  ⟨fun τ ↦ light dial τ e, fun τ lift ↦ flare τ dial lift hearing⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
