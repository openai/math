module

public import OAI.NumberTheory.Langlands.Fock.Wardrobe
import OAI.NumberTheory.Langlands.Fock.Boundary
import OAI.NumberTheory.Langlands.Fock.RackClosure
import OAI.NumberTheory.Langlands.Fock.PortProof
import OAI.NumberTheory.Langlands.Fock.LobbyProof

/-! Assembly for boundary passage. -/

public section

namespace OAI.NumberTheory.Langlands.Fock

theorem boundary_assembly [BUP.Law] [Probe.BankAPI] : WardrobeLaw :=
  letI := rack_closed
  letI := lobbyLaw
  letI := portLaw
  wardrobeLaw

end OAI.NumberTheory.Langlands.Fock
