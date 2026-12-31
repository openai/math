module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Branching.EAlg SmoothBranching.EAlg
open scoped ENat

/-- Preparation in E for the auxiliary machines only; no allocator channels. -/
def Foothold (θ : Turf) (r : ℝ) (v : Ground (Ten ℝ)) (k : ℕ∞) (P : ℝ)
    (Ω : Set (V 4)) : Prop :=
  ∃ e, HallE e 0 r v k P ∧ e.na = 0 ∧
    (∀ t x, x ∈ ke r → (e.expand 0).C v t x = 0) ∧
    (e.expand 0).Damped P v (ke r) ∧
    (∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met v) (ke r)) ∧
    (e.expand 0).Armored v (ke r) (shopE r) ∧
    (∀ z ∈ e.locus, z ∈ Ω) ∧
    (∃ i, Cipher i e k P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
