module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Budget

/-!
# Horizontal docket: closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem docketAPI
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : DocketAPI R := by
  have k := Pixel.kit R
  let := (rudder k.era k.step k.voyage).1
  apply docketProof k
  intro I e l S he tax
  exact he.east_budget tax

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
