module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# The axioms including projection and control

Special properties of split projection (`Split`, `SplitCost`) can be obtained
by replication approximation. The axioms here do not require the symmetries
themselves. Compare Wflag:lem:EN1-projection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {V : Type}

/-- Split projection does not increase cost with split references.
Posited for one reference per place; one can then pass to general lists by
the same mixing argument as for convexity. -/
class SplitCost (W : World K V) : Prop where
  le {A B : Lab K} (s : Finset V) (z : ∀ v, State (W.loc v) (A.prod B))
      (hz : ∀ v, IsSplit (z v)) (x : State W.gen (A.prod B)) :
    W.localCost s z (splitProj x) ≤ W.localCost s z x

/-- Entropy geometry axioms used for emitter theory. -/
class GoodWorld (W : World K V) : Prop extends WorldLaw W, SplitCost W where
  splitGen : Split W.gen
  splitLoc (v : V) : Split (W.loc v)
  controlGen : Control W.gen
  controlLoc (v : V) : Control (W.loc v)

attribute [instance] GoodWorld.splitGen GoodWorld.splitLoc
attribute [instance] GoodWorld.controlGen GoodWorld.controlLoc

variable (W : World K V) [GoodWorld W]

instance (p : RefSite V) : Split (W.geo p) := by
  cases p with
  | gen => exact inferInstanceAs (Split W.gen)
  | loc v => exact inferInstanceAs (Split (W.loc v))

instance (p : RefSite V) : Control (W.geo p) := by
  cases p with
  | gen => exact inferInstanceAs (Control W.gen)
  | loc v => exact inferInstanceAs (Control (W.loc v))

end OAI.NumberTheory.Langlands.EN
