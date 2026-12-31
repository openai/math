module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Centered coordinates

Move between absolute and centered clocks for a host;
for a particular case, include the comoving coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

namespace Loom
variable [Epoch] (L : Loom) (c : ℝ)

lemma chart_center (x : X 4) :
    L.chart (x + X.cons c 0) = (L.center c).chart x + X.cons c 0 := /-impl-/ by
  simp [Loom.chart, Loom.center, Source.chart, ← X.cons_add]

lemma back_center (x : X 4) :
    L.back (x + X.cons c 0) = (L.center c).back x + X.cons c 0 := /-impl-/ by
  simp [Loom.back, Loom.center, Source.unchart, ← X.cons_add]

end Loom

namespace Rail
open Cyl Wedge Ribbon

variable [Epoch] (A : Rail) (L : Loom)

lemma map_center (y : X 4) :
    L.chart (A.toAligned (y + A.c.offset)) = A.map L y + A.c.offset := /-impl-/ by
  have he : A.toAligned (y + A.c.offset) = com focus rates 0 y + A.c.offset := by
    simpa only [zero_add] using! com_add focus rates 0 y A.c.center
  rw [he, Case.offset, L.chart_center]
  rfl

lemma unmap_center (x : X 4) :
    uncom focus rates A.c.center (L.back (x + A.c.offset)) =
      A.unmap L x + A.c.offset := /-impl-/ by
  rw [Case.offset, L.back_center]
  simpa only [zero_add] using! uncom_add focus rates 0 _ A.c.center

lemma aligned_unmap (x : X 4) :
    A.toAligned (A.unmap L x + A.c.offset) = L.back (x + A.c.offset) := /-impl-/ by
  rw [← unmap_center]
  exact com_uncom ..

end Rail

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
