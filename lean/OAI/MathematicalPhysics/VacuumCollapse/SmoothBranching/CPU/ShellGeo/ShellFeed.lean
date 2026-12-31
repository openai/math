module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo.ShellGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspPlayer

/-!
# Inputs for message-amplitude tables (Cl)

The optical heads are built from station data; at this point we don't
need to know the actual indicial expansion put into the motor. This
module defines the chart and slow/fast pieces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Ultra Param Stab Feas EAlg Cal Low Bridge

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

@[instance_reducible] def redRead : RedRead where
  chart := fun s => Frame.chart (inp s).frame
  unchart := fun s => Frame.unchart (inp s).frame
  cut := fun s => Cusp.mask (take s).cut
  mixed := mixer
  slow := fun s => (inp s).slow

attribute [local instance] redRead

abbrev lift : Hy (Plate → ℝ → Matrix SymIx TT ℝ) := fun s => (inp s).J
abbrev conn : Hy (Plate → ℝ → Matrix SymIx SymIx ℝ) := fun s => (inp s).R
abbrev flow : Hy (Plate → ℝ → ℝ → Matrix SymIx SymIx ℝ) := fun s t u => (inp s).K u t

@[instance_reducible] def mkMotor
    (center : Hy (Plate → ℝ → Bridge.Shell))
    (base : Hy (Plate → Symbols))
    (slope : Hy (Plate → Fld →ₗ[ℝ] Symbols)) : Motor where
  center := center
  base := base
  slope := slope
  lift := lift
  conn := conn
  flow := flow

variable [Device]

structure Reels [Session] (W : Work) (s : Var Plate) (c t : Var ℝ) : Prop where
  slow   : Comp (plan .low) W (RedRead.slow s t)
  lift   : Comp (plan .low) W (lift s t)
  conn   : Comp (plan .low) W (conn s t)
  mixed  : Comp (plan .low) W (mixer s t)
  flow (u : Var ℝ) : ValidTime W c u → Here W (u ≤ t) →
    Comp (plan .low) W (flow s t u)

/-- Optical ingredients of the motor work on an annual ticket. -/
class Feed : Prop where
  run [Playback] [Play.Plant] [Scale]
      (center : Hy (Plate → ℝ → Bridge.Shell)) (base : Hy (Plate → Symbols))
      (slope : Hy (Plate → Fld →ₗ[ℝ] Symbols)) {s : Hy Plate} :
    AlivePlate s →
      letI := mkMotor center base slope
      RunsMotor s
  comp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {j : Hy ℕ} {t : Var ℝ} :
    WriteHere W i b j →
    ValidTime W (start i) t →
    Reels W (cal.labelStack i) (start i) t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.ShellGeo.redRead

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo
