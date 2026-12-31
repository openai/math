module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Hydration
import OAI.NumberTheory.Langlands.BlochKato.Kit.HydrationBundle
import OAI.NumberTheory.Langlands.BlochKato.MirrorCore
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.BlendClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.MechanicalClosure

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open scoped Section.Closed
attribute [local instance]
  Section.Fam.SweepAPI.proved replicaAPI stabilizeAPI mechanicalAPI

public theorem hydrationAPI : HydrationAPI := by
  constructor
  intros
  exact hydration_bundle (fun E _ P => E.flip_obj P) ‹_›

end OAI.NumberTheory.Langlands.BlochKato.Kit
