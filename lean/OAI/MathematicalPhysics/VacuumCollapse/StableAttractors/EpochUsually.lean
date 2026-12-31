module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.SecondFoundryInstallable

/-!
# Working at usual epochs

For the parameter hierarchy (Example and Extraction).

There is one notion of "usual": eventual truth for the schedule filter
(`BySchedule`, in `Epoch.Basic`). We provide here a second presentation
`Usually` for work **after** the station installation. It folds installability
into the filter. This lets much of the construction import only the definition
layer for installability, not the deep proof that it holds.

* `BySchedule.usually` casts from the base layer.
* The discharge in `Second.Foundry.Discharge` proves `Epoch.usual_eq_tails`
  and `Usually.bySchedule`, using that the extra assumption is itself
  guaranteed by a schedule.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Filter

namespace Epoch

def usual : Filter Epoch :=
  tails ⊓ principal {e | @Installable e}

end Epoch

/-- Eventually, in the hierarchy of parameters. -/
def Usually (P : [Epoch] → Prop) : Prop := ∀ᶠ p in Epoch.usual, @P p

theorem BySchedule.usually {P : [Epoch] → Prop} (h : BySchedule P) : Usually P :=
  (show Epoch.usual ≤ Epoch.tails from inf_le_left) h

namespace Usually

variable {P Q : [Epoch] → Prop}

theorem all (h : ∀ [Epoch], P) : Usually P := Eventually.of_forall @h

theorem mp (h : Usually P) (g : Usually (P → Q)) : Usually Q := Eventually.mp h g

theorem mono (h : Usually P) (g : ∀ [Epoch], P → Q) : Usually Q := Eventually.mono h @g

theorem and (h : Usually P) (g : Usually Q) : Usually (P ∧ Q) := Eventually.and h g

end Usually

theorem ladder : Usually Ladder :=
  ladder_by_schedule.usually

namespace Early

open Epoch

variable {i : ℕ}

theorem lt_num {x : [Epoch] → ℕ} (h : Early i x) :
    Usually (x < Epoch.num i) :=
  h.lt_num_by_schedule.usually

theorem lt_big {x : [Epoch] → ℝ} (h : Early i x) :
    Usually (x < Epoch.big i) :=
  (h.map (⌈·⌉₊)).lt_num.mono fun h =>
    lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr h)

theorem gt_tiny {x : [Epoch] → ℝ} (h : Early i x) :
    Usually (0 < x → Epoch.tiny i < x) :=
  (h.map Inv.inv).lt_big.mono fun h hx =>
    (inv_lt_comm₀ (big_pos i) hx).mpr h

end Early

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
