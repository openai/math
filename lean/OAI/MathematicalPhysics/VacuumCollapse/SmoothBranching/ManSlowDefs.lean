module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Subexponential growth at a filter

`SlowCAt l t f x` asserts smoothness near `x` together with bounds subexponential
in `|t|` on the derivatives of every order. Here `t` is a time label, not a variable
of differentiation. For example, on compact windows moving towards an end of an
annulus, one takes `l` to be the relevant end filter and `t` the window center; the
independent variable may include window-relative time.

There need not be one neighborhood on which *all* the bounds hold. Even for a single
order, the neighborhood can depend on the exponent. But if the hypothesis holds at
each point in a compact set, then the resulting subexponential bounds are uniform on
that compact set.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Asymptotics
open scoped Topology ContDiff

variable {I E F : Type*}

/-- Subexponential growth. -/
def Slow [SeminormedAddGroup E] (l : Filter I) (t : I → ℝ) (v : I → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → v =O[l] fun i => Real.exp (ε * |t i|)

/-- Smooth, all derivatives with subexponential growth. -/
structure SlowCAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : Filter I) (t : I → ℝ)
    (f : I → E → F) (x : E) : Prop where
  smooth : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f p.1) p.2
  jet (j : ℕ) : Slow (l ×ˢ 𝓝 x) (fun p => t p.1)
    (fun p => iteratedFDeriv ℝ j (f p.1) p.2)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
