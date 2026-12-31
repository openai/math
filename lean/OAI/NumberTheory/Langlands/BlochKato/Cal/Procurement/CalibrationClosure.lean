module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Procurement
import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Horizon
import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Seating
import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Program
import OAI.NumberTheory.Langlands.BlochKato.Cal.LongPlane.CalibrationClosure
import OAI.NumberTheory.Langlands.Noise.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

theorem Procurement.proved : Procurement := by
  let := LongPlane.proved
  let := Noise.thermal
  refine Mission.procure Mission.lighted ?_
  intro μ n
  obtain ⟨K⟩ := Pit.keyboard μ
  obtain ⟨s⟩ := Pit.Pier.season K Pit.campaigns n
  exact (s.stage s.audience (fun i => Pit.Pier.Horizon.transmits μ i s.K)).plays μ.lighted


end OAI.NumberTheory.Langlands.BlochKato.Cal
