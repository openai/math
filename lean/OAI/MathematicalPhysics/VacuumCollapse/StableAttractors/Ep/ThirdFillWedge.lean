module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

-- internal

/-!
# Wedge in Eulerian coordinates

Used with rim parameter `a` typically between 0.1 and 60. See also `Third.Wedge.World` for geometry.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Wedge in Eulerian coordinates. -/
def wedge [Epoch] [Cur] : ℝ → Set (X 4) := /-impl-/
  fun a => chart '' (play chart a).wedge

/-- Wedge excluding the axis. -/
def Wpunct [Epoch] [Cur] : ℝ → Set (X 4) := /-impl-/
  fun a => chart '' ((play chart a).wedge ∩ (play chart a).punct)

theorem Wpunct_subset [Epoch] [Cur] (a : ℝ) : Wpunct a ⊆ wedge a := /-impl-/
  Set.image_mono Set.inter_subset_left

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
