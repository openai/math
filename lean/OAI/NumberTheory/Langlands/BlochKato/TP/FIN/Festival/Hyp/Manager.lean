module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.TicketOffice
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.API

/-! Obtaining the ticket office. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio ENV

theorem Festival.Hyp.opens {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {F : Festival A p I} (h : F.Hyp) (w : Wald.API) : Nonempty (Festival.Hyp.Office F) := by
  obtain ⟨H,U,hf,hw⟩ := w h.ready.toPrimed h.chord h.strong h.safe h.vicinal
    h.illustrated h.checked.toOperates h.wing h.sound h.res (fun n => (h.ink.a n).toAction)
    (fun n => by rw [← h.v_p]; exact h.ink.l n) h.seated h.warren
  exact ⟨⟨H,U,hf,hw⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
