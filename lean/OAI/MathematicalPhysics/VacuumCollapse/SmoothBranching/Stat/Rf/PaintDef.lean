module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs

/-!
# Paints

Extension parameter for the regularity and related parts of Rf.
The paint decides the permitted operator class for a slot.
It defaults to standard; a more generous paint can include
operators transferring fields between charts.
See `Paint.Law` (`Paint.lean`) for the requirements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra

structure Paint where
  valid {I J : Type} [Fintype I] [Fintype J] :
    Budget → ℝ → Hy (FOp 3 I J) → Prop

/-- Permitted by the paint. -/
@[reducible] def InkOp (a : Paint) {I J : Type} [Fintype I] [Fintype J] :
    Budget → ℝ → Hy (FOp 3 I J) → Prop :=
  a.valid

@[reducible] def Paint.std : Paint where
  valid := StdOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
