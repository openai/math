import OAI.Geometry.ExoticSphere.CollarSlots.GridPlacements
import OAI.Geometry.ExoticSphere.SlotAction.AmbientIdentification
import OAI.Geometry.Skein.Collar.VacuumEvaluation

/-!
The restricted spatial diagram realizes the specified atlas operations and satisfies the Morita
condition.
-/

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots ExoticSphere.SlotAction
  OAI.CategoryTheory.DG

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
  {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) {h : PhaseMode}

theorem restrictedDiagram_morita : (M.restrictedDiagram W h).Segal := by
  intro x y z p q c; exact DGCat.DKEquivalence.morita (M.restrictedDiagram_segal c)

theorem realizesAtlas (A : SlotGeometry O) :
    RealizesPlacements (M.realization A.toSlotAtlas .lifted) A where
  segal := M.restrictedDiagram_morita
  joint b s := by
    rw [A.precise]
    exact M.realizesUnary _ (A.toSlotAtlas.realized_joint b s)
  pier b i := M.realizesUnary _ (A.toSlotAtlas.realized_pier b i)
  restore := M.realizesUnary _ A.toSlotAtlas.realized_restore

end

end OAI.Geometry.Skein.Collar.EquivariantModel
