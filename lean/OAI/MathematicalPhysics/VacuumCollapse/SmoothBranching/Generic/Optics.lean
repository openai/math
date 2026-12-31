module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericGeneral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.GenericDetect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationCasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan

/-!
# Generic features and their transfer to calibration

Run the two residual selections at once on the same chart. For Ce
we make the residual condition vacuous outside the plans of interest,
specifying the needed extra plan assumption as `Reserve`. This pedantry
is to keep actual hardware choices acyclic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab Cal

def Reserve (plan : Plan) : Prop :=
  ∀ g ∈ plan.circuit.emitters, ∀ i,
    LinearIndependent ℝ (Function.update (fun j => plan.design.phase g (some j)) i
      (plan.design.phase g none))

def GeneralPosition {θ : Turf} (s : Console θ) : Prop :=
  let d := optics s.cmd s.site
  d.Clear ∧ d.NoCenter

class OpticsAPI [Stadium] : Prop where
  optical (u : Arena) : u.Good → Reserve u.env.plan →
    ∀ᶠ p in residual Page, u.Has p → GeneralPosition (u.star p).toConsole

@[instance_reducible]
def spotlight [Tracks] : Spotlight where
  Featured e s := (Reserve e.plan → GeneralPosition s) ∧ s.Detects

attribute [local instance] spotlight
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.spotlight

open Ultra

section
variable [Studio] [Device] [Program] [Tracks] [CoreSeed] [Costumer]
  [Bench] [Scope] [Venue] [Display] [Stock] [Master] [MasterCasting]

theorem sensory : Sensory where
  detects := by
    filter_upwards [MasterCasting.featured, Master.generic] with _ h e
    rw [e]
    exact h.2

theorem general [BootPlan] [CorePlan] [BootPlanOK] : General where
  optics := by
    filter_upwards [MasterCasting.featured, Master.generic, CorePlan.plan, BootPlanOK.reserve]
      with _ h e hP hR
    change GeneralPosition (view generic Param.turf)
    rw [e]
    apply h.1
    change Reserve CoreSeed.env.plan
    rw [hP]
    exact hR

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.sensory SmoothBranching.Generic.general
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
