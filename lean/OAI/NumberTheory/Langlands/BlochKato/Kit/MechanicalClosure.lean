module

public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
import OAI.NumberTheory.Langlands.BlochKato.Kit.Mill
import OAI.NumberTheory.Langlands.BlochKato.Kit.InvoiceClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.CastClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.BlendClosure
import OAI.NumberTheory.Langlands.BlochKato.Cart.FreeClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.OpticsClosure

/-!
Closure: Workshop Mechanical.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open scoped Section.Closed

attribute [local instance]
  Section.Fam.SweepAPI.proved stabilizeAPI Cart.freeAPI
  replicaAPI replicaInteractionAPI replicaFamilyAPI replicaGradesAPI repEyeAPI
  flipAPI castAPI invoiceAPI

theorem mechanicalAPI : MechanicalAPI := by
  exact mill

end OAI.NumberTheory.Langlands.BlochKato.Kit
