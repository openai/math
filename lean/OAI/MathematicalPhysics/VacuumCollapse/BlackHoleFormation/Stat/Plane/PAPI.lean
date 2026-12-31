module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Target
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.DAPI

/-!
Internal interface for constructing the target angular dynamics.

The plane model may depend on the periodic pattern, but not on the actual
drive following that pattern.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false
noncomputable section

open Set Filter Topology

open SmoothBranching

def Realization : Prop :=
  Shadow →
  ∃ (T : Target) (Ω : Set (V 2)), T.Geometry Ω ∧
    ∀ c : Drive (V 2), T.Pattern c →
    ∃ (τ : Trap) (m : Drive Pt), Model τ m ∧
      (∃ k : ℕ, 0 < k ∧ Function.Periodic m k) ∧
      ∀ d : Drive (V 2), T.Follows d c →
      ∀ z ∈ Ω,
        ∃ (v : Drive Pt) (offset : ℕ), Close τ v m offset ∧
        ∃ (ξ : V 2 → Pt) (C : ℝ), ∃ U ∈ 𝓝 z,
          0 < C ∧
          (∀ x ∈ U, ∀ y ∈ U,
            dist (ξ x) (ξ y) ≤ C * dist x y ∧ dist x y ≤ C * dist (ξ x) (ξ y)) ∧
          ContDiffAt ℝ 1 ξ z ∧
          Filter.map ξ (𝓝 z) = 𝓝 (ξ z) ∧ τ.Inside (ξ z) ∧
          ∀ x ∈ U, ∀ n, d.total n x = v.total n (ξ x)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
