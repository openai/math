module

public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
import OAI.NumberTheory.Langlands.Fr.Observation.Partial
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

/-! Closure for Observation. -/

namespace OAI.NumberTheory.Langlands.Fr

open LatticeModifications

attribute [local instance]
  ShellProof.playedAPI

public theorem Observation.proved : Observation := by
  exact Observation.of_played

end OAI.NumberTheory.Langlands.Fr
