module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Endorsement
import OAI.NumberTheory.Langlands.BlochKato.Kit.EndorseProof
import OAI.NumberTheory.Langlands.BlochKato.Kit.CastClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.InvoiceClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure

/-!
Closure point for the endorsement of Euler characteristics.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

public theorem Kit.endorsement : Kit.Endorsement := by
  have := Kit.invoiceAPI
  have := Kit.castAPI
  have := replicaAPI
  have := stabilizeAPI
  have := Section.Fam.SweepAPI.proved
  open scoped Section.Closed in exact @Kit.endorseProof _ _ _ _ _ _ _

end OAI.NumberTheory.Langlands.BlochKato
