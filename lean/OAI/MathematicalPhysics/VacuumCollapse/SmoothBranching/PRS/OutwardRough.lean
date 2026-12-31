module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Rough wave inversion — chamber interface

To deal with arbitrary frequency we work at energy regularity. The statement
here uses smooth input fields (and smooth outputs) but the estimates do not
depend on their high norms. Compare PRS III.G. Our formulation allows errors
that have all derivatives (at fixed orders) bounded by subpowers; a low
frequency solution mechanism is to be applied afterwards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open WJ Storm Ultra Set
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Chamber fields: twisted, supported inside the rim, smooth at all fixed orders. -/
structure Storm.Player (r P : Hy ℝ) (z : Hy ℂ) (u : Hy (Ground (I → ℂ))) : Prop where
  cd (k : ℕ) : Ev (u.Class k univ)
  per : Ev (u.Per univ)
  twist : Ev (Twist P z u)
  ball : Ev (InBall r u)

/-- Approximate response modulo a tame residual. We will only need this with
a `Weight`; `K` is the high frequency. -/
def Rough (K P : Hy ℝ) (z : Hy ℂ) (r : Hy ℝ) (R : Hy (V 4 → ℝ))
    (L : Hy (Ground (LC I ℝ))) : Prop :=
  ∀ f : Hy (Ground (I → ℂ)), Storm.Player r P z f →
      Ev (dn (cell P) R f.uncurry ≤ 1) →
    ∃ u s : Hy (Ground (I → ℂ)),
      Storm.Player r P z u ∧
      Storm.Player r P z s ∧
      Ev (ContDiff ℝ ∞ s.uncurry) ∧
      (∀ k : ℕ, s ≲g[Budget.subpow 0 K, Ground.Iso k (Icc 0 P)] 1) ∧
      zn (cell P) R u.uncurry ≲[Budget.poly 0 K] 1 ∧
      Ev (xn (cell P) R u.uncurry +
        dn (cell P) R (wcC L u + s - f).uncurry ≤ (Real.log K)⁻¹)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
