module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reverse
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Preparation for reversed time (Ir)

We will prepare settings for the reversal of the shrinking chamber,
using interior witnesses. Only the auxiliary equations are being
stabilized here; we give the ancient uniqueness consequence needed.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

def Scene.Counter (s : Scene) (u : Ground (Ten ℝ)) : Prop :=
  ∀ a (w : Ground (Vec ℝ)) (T : ℝ),
    (∀ z : V 4, z 0 ≤ T → sp z ∈ ki → ContDiffAt ℝ 100 w.uncurry z) →
    (∃ B, ∀ z : V 4, z 0 ≤ T → sp z ∈ ki → jnorm 100 w.uncurry z ≤ B) →
    (∀ z : V 4, z 0 ≤ T → rad (sp z) ∈ Icc 0.128 0.133 → w.uncurry z = 0) →
    (∀ z : V 4, z 0 ≤ T → sp z ∈ ki → (s.aux a u w).uncurry z = 0) →
    ∃ t ≤ T, ∀ z : V 4, z 0 ≤ t → sp z ∈ ki → w.uncurry z = 0

class CounterAPI : Prop where
  prepare {u : Ground (Ten ℝ)} {θ : Turf} {P ν : ℝ}
      (k : ℕ) (hk : 10000000 ≤ k)
      (hθ : θ.Valid) (hl : 1 ≤ P)
      (hu : Profile (k + 500) u) (pu : Function.Periodic u P)
      (gu : ∀ t x, x ∈ ki → Reduced.Good (u t x))
      (hi : Inflow (met u) (Icc 0.120 0.133))
      (hv : ∀ z, sp z ∈ ki → weft .e u z = 0)
      (hz : Gear.Zephyr P ν (met u) ki) (hn : ν < 1.1 / (θ.S : ℝ))
      (hw : ∀ a b : ℝ, a + 0.1 ≤ b →
        Coord.NoHomothety (fun z => mat (gland .e u z))
          {z | z 0 ∈ Ioo a b ∧ rad (sp z) < 0.120}) :
    ∃ i : Setup, i.RightI k P ∧
      (∀ t x, x ∈ ki → (i.expand 0).C u t x = 0) ∧
      (∀ t x, x ∈ ki → (i.expand 0).F u t x = 0) ∧
      (i.expand 0).Damped P u ki ∧
      (i.expand 0).Counter u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
