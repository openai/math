module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale

/-!
# Beat grids

A small interface for two complexified probe directions in the
representation by tiny cubes of actual deformations.

A grid is two-dimensional (row and column), with three indices each
(base, Re, Im). The needed expansion coefficients are complex linear
combinations of cube coefficients, on square faces (RETAIN THE REAL
AND IMAGINARY MIXED TERMS). No analyticity/canonical complexification of
a nonlinear map is needed.

The operators act on grids of data at a single ultra index.
When feeding them **real-valued** quantities for the complex operations,
coerce the entries to ℂ first. Booleans: false=real, true=imaginary;
false=row, true=column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

/-- Two probe parameters; along each, a base value, real step, imaginary step. -/
abbrev Grid (E : Sort*) := Option Bool → Option Bool → E

namespace Grid

/-- Row axis 0 and column axis 1. -/
def axes : Finset ℕ := {0,1}

section
variable {E : Sort*}

/-- Value at the base. -/
def base (u : Grid E) : E := u none none

/-- A square face, axes ignored except 0, 1. -/
def cube (b c : Bool) (u : Grid E) : Cu E :=
  u (if 0 ∈ bits then some b else none)
    (if 1 ∈ bits then some c else none)

theorem cube_base (u : Grid E) (b c : Bool) :
    vertex ∅ (cube b c u) = base u := rfl

theorem cube_row (u : Grid E) (b c : Bool) :
    vertex {0} (cube b c u) = u (some b) none := rfl

theorem cube_col (u : Grid E) (b c : Bool) :
    vertex {1} (cube b c u) = u none (some c) := rfl

theorem cube_pair (u : Grid E) (b c : Bool) :
    vertex axes (cube b c u) = u (some b) (some c) := rfl

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UIdx]

/-- Coefficient (at the indicated set of axes) on one face. -/
def coef (s : Finset ℕ) (b c : Bool) (u : Grid E) : E :=
  Generic.coef s (cube b c u)

theorem coef_base (u : Grid E) (b c : Bool) :
    coef ∅ b c u = base u := Generic.coef_empty _

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [UIdx]

/-- First coefficient in either of the two complexified directions. -/
def first (i : Bool) (u : Grid E) : E :=
  let s : Finset ℕ := if i then {1} else {0}
  coef s false false u + Complex.I • coef s true true u

/-- Mixed coefficient using *all four* faces. -/
def beat (u : Grid E) : E :=
  (coef axes false false u - coef axes true true u) +
    Complex.I • (coef axes false true u + coef axes true false u)

end

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port
