module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Coin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Deck.Festival
public import OAI.NumberTheory.Langlands.BlochKato.TP.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alarm
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Toll.Criterion

/-!
# Assembling the arithmetic tape API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower

attribute [local instance] MasterAPI.ambient

theorem TapeAPI.finish [StampAPI] [SendAPI] [PenaltyAPI] [StandaloneAPI]
    [KnobSectorAPI] [DeepDiagonalAPI] [HaveEdgeGeometry]
    (diag : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid] [SecondCountableTopology T.K],
      ∃ (e : T.Active true) (d : e.Diagonal), e.Valid ∧ d.Good)
    (alarm : AlarmAPI) (torque : MarkerTorque) (forge : ForgeBeacon) :
    TapeAPI := by
  have p : PriorAPI := {
    width := by
      intro B _ T _ _ _ _ X hx _ hp
      obtain ⟨e,d,_,_⟩ := diag T
      obtain ⟨s⟩ := Deck.festival d X hx
      exact s.prior _ _ _ hp
  }
  refine { get := ?_ }
  intro _ B _ T _ R edge
  have := edge.valid
  obtain ⟨e,d,_,_⟩ := diag T
  have h : Deck.Festival d := Deck.festival d
  have t := stampTariffs edge
  have a := alarm edge
  have tr := h.transit fun X hx ↦ t.rational X hx
  have coin := h.coin t tr
  have tickets : TicketBook R := ⟨a.light t (blankLaw T),coin,tr⟩
  exact ⟨tickets,a.flare tickets (h.lift t),forge torque T (Toll.criterion tr coin)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
