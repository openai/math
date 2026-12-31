module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix

/-!
# Ingredients for exterior surgery

Common inputs to both surgeries in `Top`. The fixed job `j` includes a base
station and wedge; at frequency `K` we have approximate and corrected plays
`a` and `p` on that wedge, the latter an exact stable solution with zero
forcing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Focus Aug

variable {c : Source.Config}

/-- Inputs from sections K–M to surgery, common to both stock and carve. -/
structure Provision (j : Job c) (v : Job.Venue j) (K : Scale)
    (a p : ℋ (Play c)) : Prop extends Presented v K a where
  forge : ∃ F, j.root.Engine F ∧
    ∃ hi ∈ Icc F.upper (2*F.upper), ∃ δ ∈ Ioc 0 F.top, j.D = F.drum hi δ
  cover : tsupport j.root.profile ⊆ j.box
  retune : Retune K a p.feed
  zero : Ev (p.force = 0)
  box : Ev (tsupport p.profile ⊆ j.box)
  correction : Corrected K j.base.toStage a p.feed p

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
