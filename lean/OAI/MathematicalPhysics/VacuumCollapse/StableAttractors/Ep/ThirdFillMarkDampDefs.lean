module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDampDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape

/-!
# Damping near the source ray

Interfaces available via `mark_damp` and `flat_coercive`
in `MarkDamp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER

variable [Epoch]

/-- Reference norms, reused through the packet construction. -/
def flatDamp : Side → X 4 → Norms :=
  flatStation.dampNorm

/-- Bounds and uniform coercivity of the reference norms. -/
abbrev FlatCoercive : Prop :=
  ∀ s : Side, ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → ∀ v : ℋ (X 4),
    let n : ℋ Norms := flatDamp s x
    ordinary.Dom n 1 ∧
      ordinary.Dom (‖v‖^2) (Raw.quad n.1 v) ∧ ordinary.Dom (‖v‖^2) (Raw.quad n.2 v)

/-- Near the ray, the strict damping test holds using these norms
provided the field is close through one jet and settings are the bare ones. -/
abbrev MarkDamp : Prop :=
  ∃ δ > (0 : ℝ), ∀ x : ℋ (X 4),
    Ev (x ∈ tube 1 ∧ dist x (station.orbit.ray (x 0)) ≤ δ) →
    ∀ g : ℋ TenF, Ev (CAt 1 g x) → Cv (tape 1 (g - station.g .inner) x) 0 →
    ∀ f : ℋ Frozen, Ev (f.a x = (station.par .inner).base.a x) →
      Ev (f.Damped g (flatDamp .inner) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
