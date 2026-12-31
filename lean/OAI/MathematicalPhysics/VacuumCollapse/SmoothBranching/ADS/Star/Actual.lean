module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI

/-!
# Actual cores

In extracting the singular seed and star offer we have two regimes of launches:

1. General disk-near perturbations, allowing Λ. Only disk data are used here.
2. The launch centers (unperturbed). Static ends.

The core certificates for (1) also apply to (2); `actual` names the
core in either case, with the launch sequence understood. We can assume
`Centered` only in (2), where we also prepare the special AF example
at a lower order, `afOrder`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter

def margin [ECore] : ℝ := min (ECore.clearance / 1000) 0.001

section
variable [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds]

def actual (n : ℕ) : Core where
  lam := Run.lambda n
  d := Run.d n
  gi := Chambers.gi n
  ge := Chambers.ge n
  repaired := Closed.Passage.repaired n
  h := Closed.Passage.h n
  fold := Folds.data n
  b := margin
  T := Chambers.period
  x := EmitterStart.x
  decay := EmitterStart.d

end

class ActualGood [CoreKit] [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage]
    [Folds] : Prop where
  ev : ∀ᶠ n in atTop, good Run.r (actual n)

def afOrder [Run] : ℕ := Run.r - 50000

open scoped Assembly.Target in
class Centered [Run] [LaunchBase] : Prop where
  high : 50100 ≤ Run.r
  centers : Launch.Centers Run.d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
