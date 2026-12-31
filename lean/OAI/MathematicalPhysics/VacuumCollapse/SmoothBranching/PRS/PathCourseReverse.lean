module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Outward rates from course geometry

Frequency control needed to steer through periodic metrics (PRS III).
We measure frequency in outward charts, so we also expose some helper facts
on reversing the charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

section
namespace Flight
open Cyl

class ReverseAPI : Prop where
  sliced {g : Fabric} {b : Bool} (h : Base (face b g)) {y : V 4} :
    rad (sp y) ≤ 0.14 → Sliced (gout b g y)
  inward {g : Fabric} {b : Bool} (h : Base (face b g)) {y : V 4} :
    rad (sp y) ∈ Set.Icc 0.112 0.14 → (Cone.ofSlice (gout b g y)).temporal (-(tx 0 (sp y)))
  freq_iff (g : Fabric) (b : Bool) (ν : ℝ) (K : Set (V 3)) :
    Damping.Freq ν (gout b g) K ↔ Damping.Freq ν (gi (face b g)) K
  freq {n p : ℕ} {g : Fabric} : Course.Basic n p g → ∀ b,
    Damping.Freq (2*cap n) (gout b g) {x | rad x ≤ radius}

end Flight
end

namespace Course.Basic

export Flight.ReverseAPI (freq)

end Course.Basic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
