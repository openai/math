module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Streamer
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Concert
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]

theorem streamer (R : Rates K) [R.Valid] : Capstone.MX.Streamer R := by
  constructor
  intro D dye W ℓ S p hp J fin dec rot pw ch sa rate B T A nonempty active spare valid
    infMem d fd χ song H fH y sound
  have pl : (D.baseline S).Plays D S := ⟨valid,rfl,rfl⟩
  exact play (flagAPI R) (Gait.gait R) pw ch sa rate nonempty active spare pl infMem song sound
    (Gait.service pw ch sa pl B T) (fun U _ bat => Gait.flowing ch sa pl B T U bat)

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
