module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffNear

/-!
# Joint closeness at late times

We will use this to retain small Lipschitz constants in the actual
families of chest solutions and thus in the Kerr stability inputs.
Like `Near`, it uses conormal derivatives at scri. Only in this late
box do we require such closeness; earlier the pulse program has
complex evolution (and coordinates are shifted between approximations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def field (c : Param → Chest) (x : Param × Pt) : State := (c x.1).u x.2

def lensed (c : Param → Chest) (p : Pt) (x : Param × Pt) : State :=
  (c x.1).u (p.lens x.2)

def ending (c : Param → Chest) (x : Param × Sky) : ℂ :=
  tail (c x.1).S x.2

structure FamilyNear (k : ℕ) (Z : ℝ) (c d : Param → Chest) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  slab {z p} : z ∈ params → p ∈ (late Z).set → ‖p.u‖ ∈ Icc (1/2 : ℝ) 2 →
    JetNear k (lensed c p) (lensed d p) (z,p) α
  tail {z} {p : Sky} : z ∈ params → p.1 ∈ Icc 0 1 → ‖p.2‖ ∈ Icc (1/2 : ℝ) 2 →
    JetNear k (ending c) (ending d) (z,p) α

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
