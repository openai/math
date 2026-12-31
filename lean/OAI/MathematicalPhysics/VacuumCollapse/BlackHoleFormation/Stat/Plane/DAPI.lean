module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.Machine
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
Interface of statistical dynamics. The output machine depends only on
the reference model. Every other drive (summable orbit errors in the
**one-step** maps, their first derivatives, and costs; see `Close`) is
locally reduced by a bi-Lipschitz coordinate change and bounded errors in
*total* costs.

The short-range shadow property doesn't need any limiting drive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false

noncomputable section
@[expose] public section

open Filter Set Topology

def Shadow : Prop :=
  ∀ (τ : Trap) (d : Drive Pt), (∀ n, Fits τ (d n)) →
    ∀ (z : Pt), τ.Inside z →
      ∀ (w : ℝ), |w - z.2| ≤ τ.δ / 2 →
        ∃ q, q ∈ τ.S ∧ q.2 = w ∧ ∀ n, dist (d.orbit n q) (d.orbit n z) ≤ |w - z.2|

def Dynamics : Prop :=
  ∀ (τ : Trap) (m : Drive Pt), Model τ m →
    (∃ k : ℕ, 0 < k ∧ ∀ n, m (n + k) = m n) →
    ∃ M : Machine, ∀ (d : Drive Pt) (p : ℕ), Close τ d m p →
      ∀ z, τ.Inside z →
        ∃ a : M.state, ∃ (ξ : Pt → Pt) (C : ℝ), ∃ U ∈ 𝓝 z,
          0 < C ∧
          (∀ x ∈ U, ∀ y ∈ U,
            dist (ξ x) (ξ y) ≤ C * dist x y ∧ dist x y ≤ C * dist (ξ x) (ξ y)) ∧
          ContDiffAt ℝ 1 (fun x ↦ (ξ x).2) z ∧
          Filter.map ξ (𝓝 z) = 𝓝 (ξ z) ∧
          (∀ x ∈ U, (ξ x).1 ∈ Ioo (0:ℝ) 1) ∧
          ∀ x ∈ U, ∃ K, ∀ n, |d.total n x - M.read a n (ξ x).1| ≤ K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
