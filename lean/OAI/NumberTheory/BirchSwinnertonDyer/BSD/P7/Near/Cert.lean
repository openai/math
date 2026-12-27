module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Near.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert.Initial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert.Ideal

/-!
# Observation encoding certificates

For guide see `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P7/Transport.lean`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Plan

variable {p : Plan} {n : ℕ}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Source p n Y} {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}

theorem Near.initial_cert (G : Near S g) (h : p.Good n) : G.InitialCert := by
  exact Cert.initial G h

theorem Near.ideal_cert (G : Near S g) : G.IdealCert := by
  exact Cert.ideal G

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
