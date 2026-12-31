module

public import OAI.NumberTheory.Langlands.BlochKato.CapacityAPI
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.BlochKato.Capacity
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.OutputClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.PumpClosure
import OAI.NumberTheory.Langlands.BlochKato.Cal.Procurement.CalibrationClosure

/-! Capacity closure. -/

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

public theorem capacityAPI : CapacityAPI := by
  have := Section.Fam.SweepAPI.proved
  have := stabilizeAPI
  have := replicaAPI
  have := replicaFamilyAPI
  have := replicaGradesAPI
  have := flipAPI
  have := Kit.outputAPI
  have := Kit.powerAPI
  have := Cal.Procurement.proved
  refine capacity (fun _ => inferInstance) ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ stage
  obtain ⟨h,_⟩ := stage
  exact h.power _

end OAI.NumberTheory.Langlands.BlochKato.Theater
