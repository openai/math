module

public import OAI.NumberTheory.Langlands.BlochKato.Finish
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assembly

open scoped Section.Closed
attribute [local instance]
  stabilizeAPI replicaAPI
  Section.Fam.SweepAPI.proved

theorem deck : DeckAPI := by
  constructor <;> infer_instance

attribute [local instance] deck

theorem stage : Kit.StageValueAPI := Kit.value_api

theorem invoice : Kit.InvoiceAPI := Kit.invoice_api

theorem flow : Kit.FlowAPI := Kit.flow_api

theorem assemble : Kit.AssemblyAPI := Kit.assembly_api

end OAI.NumberTheory.Langlands.BlochKato.Assembly
