module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.LeastAPI
import OAI.NumberTheory.Langlands.BlochKato.Least.Pipeline
import OAI.NumberTheory.Langlands.BlochKato.Kit.AssemblyClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.FlowAPI
import OAI.NumberTheory.Langlands.BlochKato.Kit.InvoiceClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure

/-!
# Meet-before-projection closure (P9 SW D4/D9)
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Section.Closed

public theorem Kit.leastAPI : Kit.LeastAPI := by
  have := Section.Fam.SweepAPI.proved
  have := stabilizeAPI
  have := replicaAPI
  have := flipAPI
  have := EN.emHeatTheorem
  have := Kit.assemblyAPI
  have := Kit.flowAPI
  have := Kit.invoiceAPI
  exact Least.pipeline (fun h => h.stageFlow)


end OAI.NumberTheory.Langlands.BlochKato
