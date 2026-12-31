module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PaintDef

/-!
# Principal standard modulo lower order paint

Extension of `Micro.Leading` suited to `Paint`. The order-(m−1)
remainder need not be pseudodifferential; we ask instead that it
belongs to a suitable extended calculus. This warrants strength
of pointwise estimates, even though the operators in the calculus
need not have principal symbols in general.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {I J : Type} [Fintype I] [Fintype J]

structure Lead (P : Paint) (b : Budget) (m : ℝ)
    (T : Hy (FOp 3 I J)) (a : Hy (MSym 3 I J)) : Prop where
  sym : Symb b 1 0 m a
  sub_qt : InkOp P b (m - 1) (T - qt 0 a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
