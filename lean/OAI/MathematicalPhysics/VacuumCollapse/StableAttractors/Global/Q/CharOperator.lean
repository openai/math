module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Shell

/-!
# A class of symmetric hyperbolic systems for double-null problems

One block transported along the first coordinate plus shift;
one along ± the second coordinate. Symmetrizer `diag(1,f)`. Angular
derivatives include all three directions in the lifted problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Quaternion

/-- Two horizontal and one vertical direction. -/
def angular (g : ℍ[ℝ]) : Fin 3 → ℍ[ℝ] :=
  Fin.lastCases (vertical g) (horizontal g)

/-- Triple of angular derivatives (`da` and `dv`). -/
def dang {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : Shell → E) (x : Shell) : E :=
  fderiv ℝ f x (0, angular x.2 i)

namespace Char

abbrev State (ι κ : Type) := (ι → ℝ) × (κ → ℝ)

abbrev Coeff (ι κ : Type) :=
  State ι κ × (Fin 3 → ℝ) × (Fin 3 → ι → κ → ℝ) × ℝ

variable {ι κ : Type}

namespace Coeff

def src (c : Coeff ι κ) : State ι κ := c.1

def shift (c : Coeff ι κ) : Fin 3 → ℝ := c.2.1

def cross (c : Coeff ι κ) : Fin 3 → ι → κ → ℝ := c.2.2.1

def f (c : Coeff ι κ) : ℝ := c.2.2.2

variable [Fintype ι] [Fintype κ]

/-- Algebraic and angular terms on the right-hand side. -/
def rhs (c : Coeff ι κ) (d : Fin 3 → State ι κ) : State ι κ :=
  (fun i => c.src.1 i + ∑ r, (c.shift r * (d r).1 i + c.f * ∑ j, c.cross r i j * (d r).2 j),
   fun j => c.src.2 j + ∑ r, ∑ i, c.cross r i j * (d r).1 i)

def uEq (c : Coeff ι κ) (v : Shell → State ι κ) (x : Shell) : Prop :=
  (du v x).1 = (c.rhs (fun r => dang r v x)).1

def yEq (c : Coeff ι κ) (sign : ℝ) (v : Shell → State ι κ) (x : Shell) : Prop :=
  sign • (dy v x).2 = (c.rhs (fun r => dang r v x)).2

end Coeff

/-- The quasilinear system associated with the given coefficients. -/
def PDEAt [Fintype ι] [Fintype κ] (sign : ℝ)
    (c : Shell × State ι κ → Coeff ι κ) (v : Shell → State ι κ) (x : Shell) : Prop :=
  (c (x, v x)).uEq v x ∧ (c (x, v x)).yEq sign v x

end Char

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
