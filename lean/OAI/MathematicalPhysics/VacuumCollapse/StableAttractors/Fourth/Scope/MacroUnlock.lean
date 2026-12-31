module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroForecast
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope

-- internal

set_option autoImplicit false

/-- Access the full forecast from an opaque scope.
For smaller imports when only select facts are needed,
see Time, WeatherAPI, Isolation, etc. -/
public theorem forecast [Epoch] {R : Region} {δ : ℋ ℝ} {S : Scale}
    (h : Scope R δ S) : Forecast R δ S := /-impl-/ h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope
