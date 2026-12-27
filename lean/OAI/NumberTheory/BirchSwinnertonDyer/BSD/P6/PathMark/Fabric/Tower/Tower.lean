module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.High

/-!
# Ample twists along double-patch towers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

theorem Tower.ample {X Y : QP ℚ} {p : X ⟶ Y} (t : Tower p) : Ample p := by
  induction t with
  | root => exact ample_id
  | graft d _ ih => exact d.ample.comp ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
