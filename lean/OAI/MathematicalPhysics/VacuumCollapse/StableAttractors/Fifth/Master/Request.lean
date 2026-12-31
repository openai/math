module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Rapid

/-!
# Input parameters to a master pump
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Circuit depth budget (not the tree height; both are set using
the same hierarchy level as the upper price). -/
def depth [Epoch] : ℕ := Epoch.num 17000000 ^ 4

/-- The master bank is commissioned for a single output socket
of this price and normalized target profile, positive helicity.
Its thickness and strong/weak flag are free. -/
structure Valid [Epoch] (s : ℋ Socket) (target : ℋ (X 3 → ℂ)) : Prop where
  zone : Ev (s.zone = .bank)
  cut : Ev (s.cut = false)
  lower : Ev (Ep.b + 1 ≤ s.price)
  upper : Ev (s.price ≤ Epoch.big 17000000 * Ep.s)
  rapid : ordinary.Rapid target 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
