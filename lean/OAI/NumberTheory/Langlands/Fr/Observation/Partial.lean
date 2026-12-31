module

public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
import OAI.NumberTheory.Langlands.Fr.ObservationProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ObservationBuild
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Studio
import OAI.NumberTheory.Langlands.Fr.API.Full
import OAI.NumberTheory.Langlands.Digit.Closure

/-! Framed observation (assuming PlayedAPI). -/

public section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticShtukas

theorem Observation.of_played [_root_.OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI] : Observation := by
  let := Pulse.duets
  let := Pulse.flatDuet
  let := EN.heatSplitAPI
  let := Digit.api
  exact observation (fun p => API.proved p)

end OAI.NumberTheory.Langlands.Fr
