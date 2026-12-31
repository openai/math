module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.ArchAPI.Arch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.ArchProof

/-!
# Horizontal assembly closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio

theorem archAPI
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K] [PaletteAPI K]
    (R : Rates K) [R.Valid] : ArchAPI R := by
  exact via_docket (docketAPI R)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
