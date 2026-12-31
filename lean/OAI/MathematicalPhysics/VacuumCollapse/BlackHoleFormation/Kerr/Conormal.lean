module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.DeriveFintype

/-!
# Conormal derivatives

We use five scalar vector fields on the cylinder: time translation, x dilation
and the three rotations. They span away from x=0; near x=0 they measure
conormal regularity. We also use the variant rotating tensor components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped Matrix

inductive Axis
  | time
  | radial
  | ang (i : Fin 3)
  deriving DecidableEq, Fintype

abbrev Word := List Axis

def Axis.vec : Axis → V 4 → V 4
  | .time, _ => tx 1 0
  | .radial, z => tx 0 (-x z • Kerr.ang z)
  | .ang i, z => tx 0 (Pi.single i 1 ⨯₃ sp z)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

def Z (a : Axis) (f : V 4 → E) (z : V 4) : E :=
  fderiv ℝ f z (a.vec z)

def Zs (w : Word) (f : V 4 → E) : V 4 → E :=
  List.rec (motive := fun _ => V 4 → E) f (fun a _ => Z a) w

variable (f : V 4 → E) (a : Axis) (w w' : Word)

@[simp] theorem Zs_nil : Zs [] f = f := rfl

theorem Zs_cons : Zs (a :: w) f = Z a (Zs w f) := rfl

theorem Zs_append : Zs (w ++ w') f = Zs w (Zs w' f) := by
  induction w with
  | nil => rfl
  | cons a _ ih => exact congrArg (Z a) ih

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
