module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs

/-!
# The standard class

Definitions used in particular for the operators in Rf (analytic system, energy
estimates and division). Standard pseudodifferential operators, in the (1,0)
calculus of Hörmander, with no symbolic losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

/-- Order `m` in the standard class, defined via symbolic approximations
modulo errors of arbitrarily good Sobolev order. -/
def StdOp (b : Budget) (m : ℝ) (A : Hy (FOp n I J)) : Prop :=
  ∀ r : ℝ, ∃ a : Hy (MSym n I J), Symb b 1 0 m a ∧ OrdOp b r (A - qt 0 a)

/-- `A` belongs to the standard class and has principal symbol `a` (no
homogeneity implied). -/
structure Leading (b : Budget) (m : ℝ) (A : Hy (FOp n I J)) (a : Hy (MSym n I J)) : Prop where
  sym : Symb b 1 0 m a
  sub_qt : StdOp b (m - 1) (A - qt 0 a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
