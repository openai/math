module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Auxiliary wave machines at periodic stations

Applying chamber stability theory to these machines. Here are contracts
for the regularity and compatibility of the machines themselves, also
for the transport estimate under damping. The period is held fixed; see
`Lease` for perturbation results.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg
open scoped ENat

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

structure Scene.PostAux (s : Scene) (γ : ℕ) (u : Ground G) (K : Set (V 3))
    (c : Shop) (P : ℝ) : Prop where
  post (a : Aux) : (s.auxMach γ a u).Post c P 250000
  armored_iff : s.Armored u K c ↔ ∀ a, (s.auxMach γ a u).NoTrail c 32 (-4)
  cold (a : Aux) {θ : Turf} (hθ : θ.Valid) (hd : s.Damped P u K)
    {ν : ℝ} (hν : ν < 1.1 / (θ.S : ℝ)) (hz : Gear.Zephyr P ν (met u) K)
    {j} (hj : j ∈ Icc 1 40) :
    (s.auxMach γ a u).Cold c P j (-4)

class WindAPI : Prop where
  postAuxI {i u k P} (h : HallI i u k P)
      (hk : 1000000 ≤ k) (hl : 1 ≤ P)
      {γ : ℕ} (hr : Ready γ ki u) :
    i.shrink.PostAux γ u ki shopI P
  postAuxE {e ξ r v k P} (h : HallE e ξ r v k P)
      (hk : 1000000 ≤ k) (hl : 1 ≤ P)
      {γ : ℕ} (hr : Ready γ (ke r) v) :
    (e.expand ξ).PostAux γ v (ke r) (shopE r) P

namespace HallI

export WindAPI (postAuxI)
end HallI

namespace HallE

export WindAPI (postAuxE)
end HallE

namespace Scene.PostAux

lemma coldI {i u P γ} (h : (Setup.shrink i).PostAux γ u ki shopI P)
    {θ : Turf} (hθ : θ.Valid) (ha : ArmorI θ i u P)
    (a : Aux) {j} (hj : j ∈ Icc 1 40) :
    (i.shrink.auxMach γ a u).Cold shopI P j (-4) := by
  obtain ⟨_, hv, hz⟩ := ha.zephyr
  exact h.cold a hθ ha.damped hv hz hj

lemma coldE {e ξ r v P γ} (h : (Setup.expand e ξ).PostAux γ v (ke r) (shopE r) P)
    {θ : Turf} (hθ : θ.Valid) (ha : ArmorE θ e ξ r v P)
    (a : Aux) {j} (hj : j ∈ Icc 1 40) :
    ((e.expand ξ).auxMach γ a v).Cold (shopE r) P j (-4) := by
  obtain ⟨_, hv, hz⟩ := ha.guard.zephyr
  exact h.cold a hθ ha.guard.damped (hv.trans_le (by gcongr; norm_num)) hz hj

end Scene.PostAux

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
