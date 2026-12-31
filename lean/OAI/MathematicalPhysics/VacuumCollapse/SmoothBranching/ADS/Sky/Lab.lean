module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate

/-!
# Undoing the wall marking of the yard

Wall cylinders, yard coordinates and laboratory coordinates here
all have time increasing to the past.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo Wave Ultra
open scoped Topology ContDiff Matrix

/-- Rotation at angular velocity `w`. -/
def rot (w : V 3) (t : ℝ) : Mat 3 3 :=
  S3.rotate (S3.exp ((t / 2) • w))

variable [Request] [Design] [Scene] [Puffer]

section
variable [Yard] [UIdx]

/-- Inverse to the marking, in yard coordinates. -/
def unwind (q : cyl) : V 4 :=
  let s := q.1 / (1 + Puffer.d0)
  Yard.psiInv (tx s ((rot Puffer.ω s)ᵀ *ᵥ q.2.1))

/-- Exact inversion; exact compact pullback for any local inverse. -/
structure Lab : Prop where
  cd : Cd cyl (flat 4) ∞ unwind
  face (q : cyl) : defZ (unwind q) = 0
  right (q : cyl) : Yard.mark (unwind q) = q
  left (p : V 4) : defZ p = 0 → unwind (Yard.mark p) = p
  metric (φ : cyl → V 4) (q : cyl) :
    (∀ᶠ y in 𝓝 q, defZ (φ y) = 0 ∧ Yard.mark (φ y) = y) →
    CdAt cyl (flat 4) 1 φ q → |φ q 0| ≤ Yard.reach →
    cyl.pullback (flat 4) φ Yard.g q = Yard.scale (φ q) ^ 2 • cylMetric q

end

class LabAPI [Yard] : Prop where
  good : Ev Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
