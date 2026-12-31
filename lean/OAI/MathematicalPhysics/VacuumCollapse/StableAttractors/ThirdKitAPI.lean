module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Tracks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Races

-- internal

/-!
# Nominal placement theorem

Spacing guarantees for the particular seating, wires and rulings on
the nominal station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

/-- Installed ruling lines come precisely from valid lenses. -/
theorem Region.mem_rulings [Epoch] [Cur] {R : Region} {r : Ruling} :
    r ∈ R.rulings ↔ ∃ l : Kit.Lens, l.Ok ∧ r = l.ruling R := /-impl-/ Iff.rfl

namespace Kit
open Ep

/-- Non-collision properties including wiring and ruling clearance. -/
theorem spacing : Usually Spacing := /-impl-/
  (Shop.Aero.usually.and Shop.usually_clear).mono fun ⟨_, h, g⟩ =>
    ⟨Shop.Studio.margin, Shop.depth_law, Shop.wiring, h, g, Shop.traffic, Shop.census⟩

/-- Probes do not visit foreign gates. -/
theorem probe_gate :
    Usually (∀ (a b : ℋ Addr) (i j : ℋ ℤ) (s : ℋ ℝ),
      Cast.Here (.probe a i) s → Ev (b ∈ board.gates) →
      Close ((Cast.probe a i).pt s) (gatePt b j) → Ev (a = b ∧ i = j)) := /-impl-/
  Shop.Aero.usually.mono fun _ _ _ _ _ _ => Shop.probe_gate

end Kit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
