module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.BladeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.API
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.Ovation
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.Manager
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.BandSet.Closure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

theorem criteriaAPI [BladeAPI] [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K) (w : ENV.Wald.API) : CriteriaAPI K := by
  intro A p _ I _ _ F h
  have plays := Lab.BandSet.plays A F.band h.wing h.card h.vicinal h.det h.horiz
    (fun x _ => h.soil_vital x)
  exact h.ovation rc fr plays (h.opens w).some

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
