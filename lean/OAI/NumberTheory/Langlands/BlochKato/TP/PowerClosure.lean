module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Power
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure

/-!
Power at every epoch.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]

public theorem powered (R : Rates K) [R.Valid] : Powered R := by
  refine ⟨?_, fun E => zoom_exists Point.completion E⟩
  intro i epoch
  have s := (Crown.treasury (epoch := epoch) R).troupe
  intro _ _ _ stage
  exact s.summit.battery s.pixel s.morning.sound stage

end OAI.NumberTheory.Langlands.BlochKato.TP
