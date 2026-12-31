module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Residual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Double null system [V, Q2]

* `Sat`: determined first-order system evolved by hyperbolic PDE.
* `Perfect`: the full overdetermined system (also first-order).
  Packaged to see which constraints to impose on the faces
  (`OutAt, InAt`) and corner (`CornerAt`) of a characteristic
  rectangle in (u,y).
* `Sol`: regular solution on a region, in the ambient calculus
  on Shell (also suitable up to closed faces).

See API for propagation of `Perfect` in `Sat` solutions,
GeomAPI for geometric meaning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev Field := Shell → State

/-- Coefficients of the evolution system in the form for Char. -/
def coeff : Shell × State → Char.Coeff ix iz
  | (x, s) =>
    let y := x.1.2
    ((f s • rhsN y s, rhsL y s), - b s, cross s, f s / 2)

-- Regularity of the cross matrix on its own (for the far region).

theorem contDiff_cross_entry {n : WithTop ℕ∞} (i j k) :
    ContDiff ℝ n (fun s => cross s i j k) := by
  cases j <;> cases k <;> simp only [cross, E] <;> try exact contDiff_const
  split_ifs <;> fun_prop

theorem contDiff_cross {n : WithTop ℕ∞} : ContDiff ℝ n cross :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    contDiff_cross_entry i j k

variable (v : Field) (x : Shell)

def L := - dy v x
def N := (f (v x))⁻¹ • (du v x + ∑ j, b (v x) j • dang j v x)
def e (i : Fin 2) := ∑ j, E (v x) i j • dang j v x

/-- Evolution system at a point. Schematically:

* `N v.A − (cross ∂ang v.B) / 2 = rhsN`
* `L v.B − crossᵀ ∂ang v.A = rhsL`

See Components for individual rows. -/
abbrev Sat := Char.PDEAt (-1) coeff v x

structure FaceAt : Prop where
  det_pos : 0 < det (v x)
  dup : agree (v x)
  spin : dv v x = (vA (v x), vB (v x))

/-- Outgoing face constraints. Use only y and angular derivatives. -/
structure OutAt : Prop extends FaceAt v x where
  pde : (coeff (x, v x)).yEq (-1) v x
  cp (i) : cop x.1.2 (v x) (e v x) (L v x) i = 0
  cs (i j) : cot x.1.2 (v x) (e v x) (L v x) i j +
    cot x.1.2 (v x) (e v x) (L v x) j i = 0

/-- Incoming face constraints. Use only u and angular derivatives. -/
structure InAt : Prop extends FaceAt v x where
  pde : (coeff (x, v x)).uEq v x
  lapse_eq (i) : lapse x.1.2 (v x) (e v x) i = 0
  twist_eq (i j) : twist x.1.2 (v x) (e v x) (N v x) i j = 0
  ric_eq (i j) : ric x.1.2 (v x) (e v x) (N v x) i j = 0

/-- Section constraints. Use only angular derivatives. -/
structure CornerAt : Prop where
  gauss_eq (j) : gauss x.1.2 (v x) (e v x) j = 0
  codazzi_eq (j) : codazzi x.1.2 (v x) (e v x) j = 0
  col_eq : col x.1.2 (v x) (e v x) = 0
  coeScr_eq (j) : coeScr x.1.2 (v x) (e v x) j = 0

/-- Desired first-order system at a point. -/
structure Perfect : Prop where
  out : OutAt v x
  inc : InAt v x
  corner : CornerAt v x

theorem Perfect.sat {v : Field} {x : Shell} (h : Perfect v x) : Sat v x :=
  ⟨h.inc.pde, h.out.pde⟩

structure Sol (k : ℕ) (v : Field) (s : Set Plane) : Prop where
  smooth : COn k v (tube s)
  perfect : ∀ x ∈ tube s, Perfect v x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
