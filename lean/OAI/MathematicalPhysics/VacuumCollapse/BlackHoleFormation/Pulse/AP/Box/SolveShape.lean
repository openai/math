module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveBox

/-! # Neighborhoods of boxes -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

variable (B : Box)

/-- Weak regularity for compactness and collars; thin and pinched boxes allowed.
Smooth boundary functions. -/
structure Tidy : Prop where
  time : B.lo ≤ B.hi
  cd_bot (v) : v ∈ Icc B.lo B.hi → ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ B.bot u
  cd_top (v) : v ∈ Icc B.lo B.hi → ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ B.top u

def fatten (δ : ℝ) : Box where
  lo := B.lo - δ
  hi := B.hi + δ
  bot v := B.bot v - δ
  top v := B.top v + δ

/-- Exterior side of the quadrant including incoming faces. -/
def behind : Set Pt :=
  {p | p.v ≤ B.lo ∨ p.w ≤ B.bot p.v}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box
