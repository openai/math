module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Exhibition
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Applause
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.Manager
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.BandSet.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.FrostProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.RCClosure

/-!
# Mikado exhibition closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Studio

theorem exhibitionAPI [PeriodRings] : ExhibitionAPI := by
  let := Fabric.forestTheorem
  let := bearingTheory
  intro K _ _ _ _ _ _ _ _ _ _ _ _ R _ p _ Δ ι d _ _ _ _ _ _ _ _ c I J _ _ _ _
    hc t u r m ht hu rt rel tate fl er em A e z
  apply exhibits hc t u r m ht hu rt rel tate fl er em z
  intro F h
  have plays := FIN.Lab.BandSet.plays A.S F.band h.wing h.card h.vicinal h.det h.horiz
    (fun x _ => h.soil_vital x)
  exact season (Pixel.kit R).receipt Fabric.frostTheorem plays (h.opens ENV.Wald.api).some

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
