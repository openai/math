module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PitchHot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PairAcuteAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Rig.Diapason
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stile
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Loft
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Pavilion
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Consonant

/-! Pitch API derivation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

theorem pitchPairAPI [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K)
    (hot : ∀ E (p : ℕ), [Fact p.Prime] → HotStep E p) : PairAcuteAPI K := by
  intro A p _ I _ _ F h
  unfold Criteria.PairAcute
  filter_upwards [Board.nimble p, Lab.panel_placed p] with b n pl
  obtain ⟨_,cnt⟩ := Lab.Panel.counter (Lab.panel p b) h.wing.under.toBasic
  filter_upwards [(h.rig n rc fr 0).pitches] with D hd
  have all (g : (F.bench b D).Cool (F.pass b)) (v) : (F.bench b D).Ringing v := by
    rcases eq_or_ne v g.near with rfl | away
    · exact fun e t => h.entry_line g pl cnt e 1 t
    · exact (h.air g v away).ringing g
  obtain ⟨_,w⟩ := hd all
  intro _ _ _ _ P
  exact w.pairAcute (hot A.E p) P

theorem pitchAPI [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K)
    (hot : ∀ E (p : ℕ), [Fact p.Prime] → HotStep E p) : AcuteAPI K :=
  PairAcuteAPI.acute (pitchPairAPI fr rc hot)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
