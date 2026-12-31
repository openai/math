module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Base

/-!
# Bounded cost of short transits of the expanding chamber

Uniform in location (any depth), for bounded elapsed slice-time. See the
first-light analysis (Ao1 in the manuscript).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight

set_option autoImplicit false
@[expose] public section

open Set Graph Bichar

class ShortAPI : Prop where
  short {ge T} : EGain.Calm ge T → ∀ D : ℝ,
    ∃ C : ℝ, ∀ t s e, |t - s| ≤ D →
      Through ge (chamber (Iic 0)) t e s →
      |Real.log (mult ge t e s)| ≤ C

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight
