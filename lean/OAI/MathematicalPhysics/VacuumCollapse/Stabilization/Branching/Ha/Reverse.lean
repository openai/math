module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Stability in the reversed shrinking chamber

Here we write an expanding system in chamber I with time reversed.
This is used for splicing. Cf. Ir.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped ENat

local notation "U" => Ground (Ten ℝ)

def Inflow (g : V 4 → Mat 4 4) (I : Set ℝ) : Prop :=
  ∀ z, rad (sp z) ∈ I →
    (Cone.ofSlice (g z)).temporal (-grad (fun y => rad (sp y)) z)

structure StudioR (i : Setup) (u : U) (k : ℕ∞) (P : ℝ) : Prop where
  setup : i.RightI k P
  good : ∀ t x, x ∈ ki → Reduced.Good (u t x)
  rim : Inflow (met u) (Icc 0.120 0.133)

structure GuardR (θ : Turf) (i : Setup) (u : U) (P : ℝ) : Prop where
  damped : (i.expand 0).Damped P u ki
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) ki
  zero : ∀ w : U, w.Per (Iic 0) → (Iso 100000 (Iic 0)).mem w →
    w.Class 2 (Iic 0) →
    (∀ t ≤ 0, ∀ x ∈ outer 0.127, w t x = 0) →
    (∀ t ≤ 0, ∀ x ∈ ki, (i.expand 0).dF u w t x = 0) →
    ∃ T ≤ 0, ∀ t ≤ T, w t = 0

def shopR (r : ℝ) : Shop where
  out := univ
  inner _ := outer r
  st := outerStencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
