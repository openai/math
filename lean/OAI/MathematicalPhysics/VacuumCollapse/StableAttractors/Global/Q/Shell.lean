module

public import Mathlib.Analysis.Quaternion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# The spin-frame shell

Helper coordinates for spherical sections in [V, Q2–Q7]. To carry a global
pair of angular derivatives we lift to the frame bundle of the round 2-sphere
(or rather its double cover). At unit quaternion `g`, conjugation rotates
standard coordinates `I,J,K` in imaginary space; we project to the rotated K,
and use rotated I,J as screen basis. We work with fields extended off the unit
sphere. The derivatives below are then intrinsic: e.g. with plane variables
unrestricted and quaternion variable restricted to the sphere, they use only
the restriction of the smooth field.

Convention in DN applications: the planar coordinates are u and y (or
translated/rescaled/reoriented versions of these).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Quaternion

abbrev Plane := ℝ × ℝ
abbrev Shell := Plane × ℍ[ℝ]

/-- Lift of a planar region to the spin-frame shell. -/
def tube (s : Set Plane) : Set Shell := {x | x.1 ∈ s ∧ ‖x.2‖ = 1}

/-- Imaginary quaternion associated with a vector. -/
def asQuat (x : X 3) : ℍ[ℝ] := ⟨0, x 0, x 1, x 2⟩

/-- Imaginary coordinates in ℝ³. -/
def imVec (g : ℍ[ℝ]) : X 3 := ![g.imI, g.imJ, g.imK]

/-- Rotation by unit quaternion g. -/
def rotation (g : ℍ[ℝ]) (x : X 3) : X 3 :=
  imVec (g * asQuat x * star g)

/-- Hopf projection g ↦ g K conjugate(g). -/
def theta (g : ℍ[ℝ]) : X 3 := rotation g (axis (X 3) 2)

/-- Positive screen frame at theta. -/
def screen (g : ℍ[ℝ]) (i : Fin 2) : X 3 :=
  rotation g (axis (X 3) i.castSucc)

/-- Horizontal lift of screen (rotationally parallel transport both screen axes). -/
def horizontal (g : ℍ[ℝ]) (i : Fin 2) : ℍ[ℝ] :=
  (2 : ℝ)⁻¹ • (g * asQuat (![axis (X 3) 1, -axis (X 3) 0] i))

/-- Vertical vector spinning the first screen axis into the second. -/
def vertical (g : ℍ[ℝ]) : ℍ[ℝ] :=
  (2 : ℝ)⁻¹ • (g * asQuat (axis (X 3) 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial in first planar coordinate. -/
def du (f : Shell → E) (x : Shell) : E :=
  fderiv ℝ f x ((1, 0), 0)

/-- Partial in second planar coordinate. -/
def dy (f : Shell → E) (x : Shell) : E :=
  fderiv ℝ f x ((0, 1), 0)

/-- Horizontal angular derivative. -/
def da (i : Fin 2) (f : Shell → E) (x : Shell) : E :=
  fderiv ℝ f x (0, horizontal x.2 i)

/-- Vertical angular derivative. -/
def dv (f : Shell → E) (x : Shell) : E :=
  fderiv ℝ f x (0, vertical x.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
