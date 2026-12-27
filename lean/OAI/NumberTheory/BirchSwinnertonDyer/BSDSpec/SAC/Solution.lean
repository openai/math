module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exists

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.SolutionCore

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

/-- Upgrade any full Joint to a solution. -/
public theorem solution {u} (J : P2.Joint u) (hf : J.Full) :
    ∃ r : Tickets, Solution (stockOf J r) := by
  exact solutionCore J hf

public theorem result : Theorem := by
  obtain ⟨J,h⟩ := P2.exists_joint ⟨_, Ultrafilter.of_le _⟩
  obtain ⟨r,hr⟩ := solution J h
  exact ⟨_, _, hr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
