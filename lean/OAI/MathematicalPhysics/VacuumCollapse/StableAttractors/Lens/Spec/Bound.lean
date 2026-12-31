module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Signals

-- internal

/-!
# Rough metric bound in K1.4
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec

set_option autoImplicit false

public section
noncomputable section

open ER
open Corner (rad)

variable {K : Scale}
local notation "k" => (K.val)

/-- Metric perturbation estimate of [V] K1.4 (also with higher
derivatives at cost `k`). Uses only `Spec`, even without `BeamEq`. -/
theorem bound
    {U : Set Pt} {ax : Axis} {base : TenF} {g : ℋ TenF} {F : ℋ Series}
    {beam : ScalF → CTenF → Pt → Prop}
    (hs : Spec K U ax base g F beam)
    (x : ℋ Pt) (hx : Ev (x ∈ interior U)) (hr : ordinary.Dom (rad x) 1) :
    K.g.Sym ⊤ ((g - base) ∘ ax.lab) x (fun _ => k)
      (a k ^ 2 + a k / (1 + k * rad x)) ∧
    ∀ i : Fin 4, K.g.Sym ⊤ (pd i ((g - base) ∘ ax.lab)) x (fun _ => k)
      (a k / (rad x + k⁻¹)) := /-impl-/
  hs.rough hx hr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
