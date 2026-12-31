module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Access to the nonlinear solve on concentric chambers

From guard conditions to a working hub, allowing movement of the
homogeneous inner boundary.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Reactor

local notation "U" => Ground (Ten ℝ)

def shopEAt (r a : ℝ) : Shop := { shopE r with inner := fun _ => ballE a }

class Entry : Prop where
  east {γ k : ℕ} {θ : Turf} {P r a : ℝ} {e : Setup} {ξ : Slots ℝ} {v : U} :
    600000 ≤ k → 200 * k ≤ 199 * θ.S →
    StudioE e ξ r v k P → Guard θ e ξ r v P →
    (Iso k univ).mem v → v.Per univ → Function.Periodic v P →
    Ready γ (ke r) v → a ∈ Icc 0.123 0.130 →
    Working γ P ⟨shopEAt r a, e.expand ξ, v⟩ k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
