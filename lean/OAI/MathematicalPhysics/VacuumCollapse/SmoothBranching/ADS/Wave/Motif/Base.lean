module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid

/-!
# Isotropy and angular moments at baseline

Reflecting proof (`isynth` in ADS). After making the program for a
motif, and solving for the scalar equilibrium, we have high precision
isotropy in each motif, in folded average. We also have precise
angular moment bounds (using axiality; we make the dependence on that
input explicit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Vapor] [Loft]

class BaseLaw : Prop where
  /-- Sites of one copy are together, near their assigned location. -/
  position (i : Site) : i ≠ 0 → Price (c 65) (Loft.o.q i - midpoint (copy i))

  /-- Folded palindrome. -/
  mirror (i j : Site) : (i:K) + j = Loom.N + 1 →
    Loft.o.q i + Loft.o.q j = K.pi ∧ fold (Loft.o.ρ i) = fold (Loft.o.ρ j)

  /-- Folded intra-motif isotropy. -/
  isotropic (r : K) : r ∈ copyZ.set →
    Price (0.004 * Jj) (fold (intraAvgNC Loft.o.ρ r))

  moment : Loft.o.moment.Axial → Price (0.004 * Jj) Loft.o.moment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif
