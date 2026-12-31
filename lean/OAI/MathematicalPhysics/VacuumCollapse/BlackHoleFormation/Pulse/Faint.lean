module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Small changes through the late news

For changes to pulses restricted to a late region (remember time sign),
participating in an approximation/continuity argument.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

structure Faint (a : ℝ) (r : ℕ → Param → News) : Prop where
  eventual : ∀ᶠ i in atTop, PulseFamily univ (r i)
  confined : ∃ b : ℝ, ∀ᶠ i in atTop, ∀ z p, p 0 ∉ Icc b a → r i z p = 0
  tends (z) (p) : p ∈ NP.cyl →
    TendsCAt ∞ atTop (fun i => Function.uncurry (r i)) 0 (z, p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
