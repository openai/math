module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor

/-!
# Linearized estimate inside a smaller aperture

If all sensors are in a smaller outer chamber, residuals elsewhere
don't influence the estimate on that smaller chamber.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg

local notation "U" => Ground (Ten ℝ)

class Aperture : Prop where
  estimate {γ k : ℕ} {P : ℝ} {h : Cell} {O : Set (V 3)} :
    Working γ P h k → O ⊆ h.shop.out →
    (∃ st : Micro.Stencil 3, st.Inward O) →
    Shop.Past (optic γ h.u) univ (fun _ => O) →
    (∀ z ∈ h.scene.sensors, sp z ∈ O) →
    ∃ C : ℝ, ∀ {f w : U} {A : ℝ},
      w.Per univ → (Iso k univ).mem w →
      (∀ t, h.shop.Safe t (w t)) →
      Force h f → Iso k univ f A →
      (∀ t, EqOn ((clip γ).deval h.scene h.u w t) (f t) O) →
      ∃ v : U, (∀ t, EqOn (w t) (v t) O) ∧ Iso (k-100) univ v (C*A)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor
