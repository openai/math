module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI

/-!
# Computing the inputs to join tables

Time samples for the raw ingredients of the tables of the join argument
(Cl3). We don't need that export of words, fields, tables, etc. as *exact*
data to a computer be possible. This contract asks for samples in the
precision model of the low execution proofs, amid the restrictions of an
actual printing workload.

Note that these are absolute times: we are allowed to compute with offsets
via `ValidTime` (and similarly for spacetime points).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low Feas

variable [Device]

/-- Ingredients for sampling a column of pulses. -/
structure PulseReady [Pulse] [Session] (W : Work) (i : Var ℤ) (l : Hy Lane) (t : Var ℝ) :
    Prop where
  nom : CompW (plan .low) W (Pulse.nom i l t)
  var (m : Var Fld) : FieldExec W (start i) m → CompW (plan .low) W (Pulse.var i l m t)

class PulseExec [Pulse] : Prop where
  ready [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {n : Hy ℕ} :
    WriteHere W i b n →
    ∀ l : Hy Lane, Ev (l ∈ active) →
    ∀ t : Var ℝ, ValidTime W (start i) t →
      PulseReady W i l t

variable [RedRead] [Motor]

/-- Further ingredients (indicial calculation). -/
structure MotorReady [Session] (W : Work) (s : Var Plate) (c t : Var ℝ) : Prop where
  slow   : Comp (plan .low) W (RedRead.slow s t)
  lift   : Comp (plan .low) W (Motor.lift s t)
  conn   : Comp (plan .low) W (Motor.conn s t)
  center : CompW (plan .low) W (Motor.center s t)
  base (j : Fin 3) : CompW (plan .low) W (Motor.base s j t)
  slope (m : Var Fld) : FieldExec W c m →
    ∀ j : Fin 3, CompW (plan .low) W (Motor.slope s m j t)
  flow (u : Var ℝ) : ValidTime W c u → Here W (u ≤ t) →
    Comp (plan .low) W (Motor.flow s t u)

class MotorExec : Prop where
  ready [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {n : Hy ℕ} :
    WriteHere W i b n →
    ∀ t : Var ℝ, ValidTime W (start i) t →
      MotorReady W (cal.labelStack i) (start i) t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
