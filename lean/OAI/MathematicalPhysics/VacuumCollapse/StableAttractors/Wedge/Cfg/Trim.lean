module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Cfg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Wheel

-- internal

/-!
# Strong alignment correction

ESlow.7 and [V] H6. `Cfg.trim` keeps spatial pose and changes angle
and metric to retract onto strongly aligned configurations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg

set_option autoImplicit false

public section
noncomputable section

open Cyl

variable {c : Source.Config}

-- begin internal
-- Seal off the wheel instructions. Like hiding the definition from
-- clients, this avoids accidental (very expensive) unfolding, also in
-- the kernel when re-checking with private definitions visible.

private opaque sealedVal {A : Type} (a : A) : { z // z = a } := ⟨a, rfl⟩

-- end internal

/-- Correction to enforce `defect = 0`. Uses metric jets along the ray;
retarded. Does not change spatial pose. -/
def correction (x : Cfg c) (b : Rates) : Cfg c := /-impl-/
  -- Seal whole function (constant term under sealedVal).
  (sealedVal fun {c} (x : Cfg c) b ↦ x.wind b + (x + x.wind b).fixSpin b).val x b

-- begin internal

private theorem correction_eq (x : Cfg c) (b : Rates) :
    x.correction b = x.wind b + (x + x.wind b).fixSpin b := by
  unfold correction
  rw [(sealedVal _).property]

-- end internal

/-- Trim to strong alignment. -/
@[expose] def trim (x : Cfg c) (b : Rates) : Cfg c :=
  x + x.correction b

/-- Componentwise linearization along a line. -/
@[expose] def dtrim (x : Cfg c) (b : Rates) (v : Cfg c) : Cfg c :=
  velocity (fun s ↦ trim (x + s • v) b) 0

variable (x : Cfg c) (b : Rates)

@[simp] theorem pose_correction : (x.correction b).pose = 0 := /-impl-/ by
  rw [correction_eq]
  exact zero_add (0 : ℝ → Source.Pose c)

@[simp] theorem pose_trim : (x.trim b).pose = x.pose := by
  change x.pose + (x.correction b).pose = x.pose
  rw [pose_correction, add_zero]

@[simp] theorem chart_trim : (x.trim b).chart = x.chart :=
  congrArg Source.chart (pose_trim ..)

@[simp] theorem back_trim : (x.trim b).back = x.back :=
  congrArg Source.unchart (pose_trim ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg
