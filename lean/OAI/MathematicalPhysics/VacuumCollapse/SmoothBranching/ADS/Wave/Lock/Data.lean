module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifScript
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart

/-!
# Matching masses

Reflecting proof; see ADS, `imech`, especially lock and freeze.

There are two stages:
1. A frozen scalar mass as a function of port and tween. This uses the local,
   flat approximation of the gas potential. It's available *before* choosing
   a motif layout.
2. An array mass matching with the true potential (and hence at the true
   equilibrium positions for those masses), after choosing the motif.

Each matching comes with one common level. In the frozen one this is
predicted using an auxiliary homogeneous-buffer run of the array solver;
because of localization, this predicts well for any subsequent layout with
a large such buffer around the primary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Local term (add adjusted gas potential to get total level). -/
def level [Mem.Palette] (p : Mem.Port) (t σ : K) : K :=
  let x := Mem.Palette.go p t σ 0
  x.stem.b + σ * gasH x.beta

/-- Frozen stage. -/
class Ice where
  D : K
  mass : Mem.Port → K → K

/-- Array stage. -/
class Foundry where
  D : K
  mass : Site → K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
