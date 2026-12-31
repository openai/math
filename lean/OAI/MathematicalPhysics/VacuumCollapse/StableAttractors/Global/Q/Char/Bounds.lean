module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ShellRadial

/-!
# Weighted coefficient hypotheses
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false

@[expose] public section
noncomputable section

def wtB (x : Shell) : ℝ := Real.exp (-(x.1.1 + x.1.2)/4)
def wtA (x : Shell) : ℝ := wtB x + Real.exp (3*x.1.1/2)

/-- A positive infinitesimal upper bound for the errors. -/
structure Small (δ : ℋ ℝ) : Prop where
  pos : Ev (0 < δ)
  small (a : ℝ) : 0 < a → Ev (δ < a)

abbrev System (ι κ : Type) := Shell × State ι κ → Coeff ι κ

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Bounds on the coefficients and their derivatives, uniformly along
the sequence even at the far end of a wedge.

`d` lists the nonnegative damping coefficients: thus `d.1 * X` denotes
entrywise multiplication. `f_y` below says that when evaluated on a
solution within bootstrap bounds, the symmetrizer varies slowly along
the second planar direction.
-/
structure Tame (k : ℕ) (c : ℋ (System ι κ)) (s : ℋ (Set Plane))
    (d : State ι κ) (δ : ℋ ℝ) (r : ℝ) : Prop where
  radius : 0 < r
  d_nonneg : 0 ≤ d
  bounds : ∀ x : ℋ Shell, Ev (x ∈ tube s) →
    ∀ v : ℋ (State ι κ), Ev (‖v‖ ≤ r) →
      OB k (fun z => (c z).shift) (x, v) (wtA x) ∧
      OB k (fun z => (c z).cross) (x, v) (wtB x) ∧
      OB k (fun z => (c z).src.1 + d.1 * z.2.1) (x, v) (wtA x) ∧
      OB k (fun z => (c z).src.2 + d.2 * z.2.2) (x, v) (wtB x) ∧
      OB k (fun z => (c z).f) (x, v) 1 ∧
      ∃ a : ℝ, 0 < a ∧ Ev (a ≤ (c (x, v)).f)
  small : ∀ x : ℋ Shell, Ev (x ∈ tube s) →
    OB k (fun z => (c (z, 0)).src.1) x (wtA x * δ) ∧
    OB k (fun z => (c (z, 0)).src.2) x (wtB x * δ)
  f_y : ∀ x : ℋ Shell, Ev (x ∈ tube s) →
    ∀ v : ℋ (State ι κ), Ev (‖v‖ ≤ r) →
    ∀ w : ℋ (State ι κ), ordinary.Dom w 1 →
    ordinary.Dom (w.2 + d.2 * v.2) (wtB x) →
    ordinary.Dom (fderiv ℝ (fun z => (c z).f) (x, v) (((0, 1), 0), w)) (wtB x)

/-- Derivative budget sufficient for output at order k. -/
def order (k : ℕ) : ℕ := 2*k + 64

/-- Large planar wedge. -/
def wedge (P : ℝ) : Set Plane := {x | x.1 ≤ P ∧ 0 ≤ x.1 + x.2}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
