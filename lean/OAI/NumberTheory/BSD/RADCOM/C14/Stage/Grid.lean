module

public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.C14.Param

/-! # Stage labels for C14 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.ShaFiniteness

variable (E : Curve) (p : Param)

theorem grid_stage_le : E.grid p.D ≤ E.dyadic := by
  rw [p.D_dyadic]
  exact E.grid_le_dyadic _

/-- Inclusion of the stage grid in dyadic labels. -/
def stageLabel : E.grid p.D →+ E.dyadic :=
  AddSubgroup.inclusion (E.grid_stage_le p)

@[simp] theorem val_stageLabel (g : E.grid p.D) : (E.stageLabel p g).val = g.val := rfl

theorem stageLabel_injective : Function.Injective (E.stageLabel p) :=
  AddSubgroup.inclusion_injective _

/-- On tuples. -/
def stageSites : p.Labels (E.grid p.D) →+ p.Labels E.dyadic where
  toFun r := fun i => E.stageLabel p (r i)
  map_zero' := funext (fun _ => map_zero _)
  map_add' _ _ := funext (fun _ => map_add _ _ _)

@[simp] theorem stageSites_apply (r : p.Labels (E.grid p.D)) (i) :
    E.stageSites p r i = E.stageLabel p (r i) := rfl

theorem stageSites_injective : Function.Injective (E.stageSites p) :=
  fun _ _ h => funext (fun i => E.stageLabel_injective p (congrFun h i))

end OAI.NumberTheory.BSD.RADCOM.Curve
