module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.FlagProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderClosure

/-!
# Closing the flag construction for Banner
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem flagAPI [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : FlagAPI R := by
  apply Flagstaff.proof
  intro epoch
  have k := Pixel.kit R
  exact ⟨(rudder k.era k.step k.voyage).1, Horizontal.docketAPI R⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
