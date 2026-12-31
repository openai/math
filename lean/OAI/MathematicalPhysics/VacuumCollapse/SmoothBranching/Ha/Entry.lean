module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reactor.Reactor

/-!
# Access to the nonlinear solve on concentric chambers

From guard conditions to a working hub, allowing movement of the
homogeneous inner boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Ground EAlg Reactor

local notation "U" => Ground (Ten ℝ)

def shopEAt (r a : ℝ) : Shop := { shopE r with inner := fun _ => ball a }

class Entry : Prop where
  east {γ k : ℕ} {θ : Turf} {P r a : ℝ} {e : Setup} {ξ : Slots ℝ} {v : U} :
    600000 ≤ k → 50 * k ≤ 51 * θ.S →
    StudioE e ξ r v k P → Guard θ e ξ r v P →
    (Iso k univ).mem v → v.Per univ → Function.Periodic v P →
    Ready γ (ke r) v → a ∈ Icc 0.123 0.130 →
    Working γ P ⟨shopEAt r a, e.expand ξ, v⟩ k

  west {γ k : ℕ} {θ : Turf} {P a : ℝ} {i : Setup} {u : U} :
    600000 ≤ k → 2 * k ≤ θ.S →
    StudioR i u k P → GuardR θ i u P →
    (Iso k univ).mem u → u.Per univ → Function.Periodic u P →
    Ready γ ki u → a ∈ Icc 0.120 0.127 →
    Working γ P ⟨shopR a, i.expand 0, u⟩ k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
