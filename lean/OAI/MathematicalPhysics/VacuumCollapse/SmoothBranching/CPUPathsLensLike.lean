module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale

/-!
# Matching the lens jet through J

The mismatch function Ψ defined in junction coordinates is assumed
to match a focus polynomial. The outgoing label is u; Ψ is incoming
minus outgoing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Ultra.Budget Param
open scoped FastInstances FastInstances.Normed

/-- Positive (nonnegative) part of the Hessian scale. -/
def Focus.hard (f : Focus) (p : V 3) : ℝ :=
  ‖sp p‖ ^ (f.D - 2) + |p 0| ^ (2 * f.m) + f.defocus

namespace CPU

def gradY (Ψ : V 3 → ℝ) (p : V 3) : V 2 :=
  fun i => pd i.succ Ψ p

/-- On a fixed neighborhood, J-jet bounded. At zero, matching jet. -/
structure LensLike (f : Hy Focus) (Ψ : Hy (V 3 → ℝ)) : Prop where
  near : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ ∀ p : Hy (V 3),
    Ev (‖p‖ ≤ r) → JetAt (level YY) J 1 Ψ p
  at_zero : Ev (jnorm J (Ψ - f.poly) 0 = 0)

/-- Parameter range for positive Hessian estimates. -/
structure ShapeOK [Scale] (f : Hy Focus) : Prop where
  degree : Ev (f.D = D)
  two_le : Ev (2 ≤ f.m)
  two_mul_le : Ev (2 * f.m ≤ D)
  lin : f.lin ≲[level YY] hh ^ (1 - ι)
  quad : f.quad ≲[level YY] hh ^ (1 - 2 * ι)
  defocus_nonneg : Ev (0 ≤ f.defocus)
  defocus : f.defocus ≺[level YY] 1
  dil : f.dil ≺[level YY] 1
  shift : f.shift ≺[level YY] 1

end CPU
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
