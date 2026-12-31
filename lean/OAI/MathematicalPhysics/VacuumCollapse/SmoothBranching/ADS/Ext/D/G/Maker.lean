module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Single

/-!
# Transition wave recipe: interface

The packet used already in the ordinary exterior solves, as an extra
note `Single`. It has one payment per color of the long band. This is
only the recipe signature; no correctness, covariance, or rendering
declarations here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [E.Size]

abbrev cameo (m : Menu) : Crown.Cameo := ⟨dim m, seats⟩

/-- Recipe for the long-band wave packet inserted between two stands. -/
class Maker where
  make [Zoom] (m : Menu) (h₀ : Hy (Hall ℝ)) (y₀ : Hy (Almanac ℝ))
    (h : Hall K) (y : Almanac K) : Crown.Single (dim m) seats

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
