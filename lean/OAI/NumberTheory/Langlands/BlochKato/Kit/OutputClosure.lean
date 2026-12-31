module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Output
import OAI.NumberTheory.Langlands.BlochKato.Kit.Concerto
import OAI.NumberTheory.Langlands.BlochKato.Kit.MechanicalClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.GridsClosure
import OAI.NumberTheory.Langlands.BlochKato.HS.Playback
import OAI.NumberTheory.Langlands.BlochKato.Cart.FreeClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.OpticsClosure

/-!
Closure: Workshop Output.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open scoped Section.Closed

attribute [local instance]
  Section.Fam.SweepAPI.proved stabilizeAPI Cart.freeAPI
  replicaAPI replicaInteractionAPI replicaFamilyAPI replicaGradesAPI repEyeAPI
  mechanicalAPI HS.traceAPI

theorem outputAPI : OutputAPI := by
  exact ⟨fun k rich => k.concerto rich⟩

end OAI.NumberTheory.Langlands.BlochKato.Kit
