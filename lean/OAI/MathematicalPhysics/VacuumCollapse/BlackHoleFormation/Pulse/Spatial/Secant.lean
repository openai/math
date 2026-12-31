module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.QuadDomain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wings
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field

/-!
# Smooth secants of spatial continuation

The four solutions used for a secant comparison can be near a fixed
model (small *standard* error); the increments go to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def Test (n : ℕ) (A : ℝ) (a : V 3) (δ : ℝ) (c : Chest) : Prop :=
  c.Late ∞ (7*A) ∧ Chest.Near n (7*A) c (Chest.target a) δ

structure CalmWings (θ : Quad) (A : ℝ) (W : Hy (Four → Wings)) : Prop where
  raw (w : Wing) (p : Pt) : p ∈ w.core A →
    θ.SmoothAt 1 (fun i => (W i).raw w)
      (Quad.limitFn fun i => (W i).raw w) p.ap
  seam (p : Pt) : Wing.future.band A p →
    θ.SmoothAt 2 (fun i => (W i).seam)
      (Quad.limitFn fun i => (W i).seam) p

def Nice (n : ℕ) (A : ℝ) (F : V 3 → Chest → Wings) : Prop :=
  ∃ δ > 0, ∀ a, ‖a‖^2 ≤ δ → ∀ (θ : Quad) (c : Hy (Four → Chest)),
    Ev (∀ i, Test n A a δ (c i)) → Handoff.Ready θ n A c →
    CalmWings θ A (fun i => F a (c i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
