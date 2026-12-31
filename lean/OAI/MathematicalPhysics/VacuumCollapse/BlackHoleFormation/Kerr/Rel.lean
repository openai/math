module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra

/-!
# Choosing big-oh or little-oh

We frequently state estimates simultaneously with and without a little-oh gain,
controlled by a Boolean. Here is notation for this purpose; gauges in `Ultra`
already support this generality via `GRel`. We use standard constants (base budget).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section

open SmoothBranching.Ultra

/-- `x ≲{b} y`: big-O if `b = false`, little-o if `b = true`.
Unlike `≺`, allows a zero RHS (as does `≺₀`). -/
def Rel : Bool → Hy ℝ → Hy ℝ → Prop
  | false => Bound
  | true => Little

scoped notation:50 x:51 " ≲{" b "} " y:51 => Rel b x y

instance (b : Bool) : GRel (Rel b) Budget.base where
  either := by
    cases b
    · left
      exact funext fun _ => funext fun _ => propext Budget.bound_base.symm
    · right
      exact funext fun _ => funext fun _ => propext Budget.little_base.symm

namespace Rel

variable {b : Bool} {x y z w : Hy ℝ}

theorem zero : 0 ≲{b} x := GRel.zero

theorem bound (h : x ≲{b} y) : x ≲ y := Budget.bound_base.mp (GRel.bound h)

theorem of_little (h : x ≺₀ y) : x ≲{b} y := by
  cases b
  · exact h.bound
  · exact h

theorem pre (h : x ≲ y) (g : y ≲{b} z) : x ≲{b} z :=
  GRel.pre (Budget.bound_base.mpr h) g

theorem trans (h : x ≲{b} y) (g : y ≲ z) : x ≲{b} z :=
  GRel.post h (Budget.bound_base.mpr g)

theorem add (h : x ≲{b} z) (g : y ≲{b} z) : x+y ≲{b} z := GRel.add h g

theorem mul_left (h : x ≲{b} y) (g : z ≲ w) : x*z ≲{b} y*w :=
  GRel.mul_left h (Budget.bound_base.mpr g)

theorem mul_right (h : x ≲ y) (g : z ≲{b} w) : x*z ≲{b} y*w :=
  GRel.mul_right (Budget.bound_base.mpr h) g

end Rel

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
