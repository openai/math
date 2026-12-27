module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow
import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

/-! Good-space conditions for manifolds, used in Betti comparisons. -/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open TopologicalSpace

variable {X : Type} [TopologicalSpace X]
variable (M : Stage X)
include M

theorem metrizableSpace : MetrizableSpace X := by
  have := M.locallyCompactSpace
  have := M.t2
  have := M.secondCountable
  infer_instance

theorem openLC : OpenLC X := by
  refine OpenLC.local fun x => ?_
  obtain ⟨e, he⟩ := (M.chart x).exists_map
  have := e.open_target.openLC
  exact ⟨_,he.1,e.open_source,e.toHomeomorphSourceTarget.openLC⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
