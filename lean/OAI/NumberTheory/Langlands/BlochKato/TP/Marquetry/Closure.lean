module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Cut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Scroll
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.March
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play

import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gallery.Stock.Literal
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.ManifestClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open Studio FIN

theorem api {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    [Fabric.ForestTheorem] (fr : Fabric.FrostTheorem)
    (rc : Pixel.ReceiptAPI K) : API K := by
  intro A p _ I _ _ T C F H
  filter_upwards [Board.nimble p, manifestAPI fr rc F H] with b nim m
  have s := stock C H b nim.toReady
  refine ⟨_, (hall C H b).seasoned _ s (clear C H b) (palette C H b),
    fun w hw ne => s.work ne H.infinity ?_⟩
  filter_upwards [H.cool nim rc fr,m] with D g m
  filter_upwards [Bench.ready_eventually (g.tour (H.crossing g nim.toFine)) hw ne,m w hw ne]
    with t h m
  filter_upwards [h,m] with t' h' m
  obtain ⟨hot, -, trip, le, ready⟩ := h'
  refine fun _ => ⟨ready.toPrimed, fun n => ?_⟩
  have r : Ribbon ((yard F b).q D) w t t' le n (F.pass b) :=
    ⟨ne,g,hot,trip,m le n⟩
  have a := law C H b nim.toFine le trip n ne g
  exact ⟨Gallery.trace (hall C H b) D w t t' le n s (a.mono fun _ h => h.1),
    a.mono (fun _ f => ⟨s.literal ne r f.1,f.2⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
