module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Altitude

-- internal

/-!
# Cast anchor
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false
public section

open Ep

/-- After recentering by epoch translation, the launch of any non-printing
cast converges to data in the limit basin, i.e., with good past label. -/
theorem cast_anchor :
    Usually (∀ c : ℋ Cast, Ev c.Ok → Ev (¬ c.Printing) →
      ∃ i : ℋ ℤ, ∃ u z, Cv (c.u - mark i) u ∧ Cv c.z z ∧ len z.1 < 1 ∧
        flatStation.wideZoom.Basin u z) := /-impl-/
  Shop.Aero.usually.mono fun _ _ => Shop.Light.anchor

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
