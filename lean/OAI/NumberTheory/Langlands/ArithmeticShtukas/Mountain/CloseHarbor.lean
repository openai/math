module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harbor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.HarborProof
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseClap
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.CloseHome
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-! # Harbor closure -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications

theorem harborLaw : HarborLaw := by
  have := Antennas.haveHomeLaw
  have := Emission.bareDepotLaw
  have := Emission.clapLaw
  have := snapLaw
  exact harbor_proof

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
