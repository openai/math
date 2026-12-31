module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGeo
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI

-- internal

/-!
# Ducts respect outflow
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Membership in work 20 propagates backwards along every duct ray. -/
class DuctOutflow [Epoch] : Prop where
  earlier {p : ℋ Port} {i : ℋ ℤ} {q r : ℋ (X 4)} :
    Ev (board.HasOut p) → Duct.Here (duct p i) q → Duct.Here (duct p i) r →
    Ev (X.tail q = X.tail r) → Ev (q 0 ≤ r 0) →
    Ev ((duct p i).emb r ∈ work 20) →
    Ev ((duct p i).emb q ∈ work 20)

theorem ductOutflow : Usually DuctOutflow := /-impl-/ by
  apply Lens.Travel.Pass.usually.mono
  intro _ _
  exact ⟨fun h => Lens.Travel.earlier (Lens.Travel.pilot h _) (levN 20) (by norm_num)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
