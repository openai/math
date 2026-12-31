module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-!
# Wave conventions

Reference [V], A5.1. State = displacement and velocity (coordinate time derivative on an
exact homogeneous solution). With forcing on the first row one keeps the velocity variable
rather than the time derivative throughout the second row.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open StableAttractors StableAttractors.Torus

variable {ι E : Type}

/-- Principal coefficients, spatial and mixed spatiotemporal (before factor of two). -/
abbrev WP := (Fin 3 → Fin 3 → ℝ) × X 3

abbrev WP.c (p : WP) := p.1
abbrev WP.d (p : WP) := p.2

/-- Completing the square. -/
def WP.a (p : WP) (i j : Fin 3) : ℝ := p.c i j + p.d i * p.d j

def WP.quad (p : WP) (ξ : X 3) : ℝ := ∑ i, ∑ j, p.a i j * ξ i * ξ j

/-- Strict hyperbolicity in our temporal chart. -/
def WP.Good (p : WP) : Prop := (∀ i j, p.c i j = p.c j i) ∧ ∀ ξ ≠ 0, 0 < p.quad ξ

/-- Coefficients of a linear system, principal scalar, lower a matrix family indexed by the
jet slots (none = value, some = derivative). -/
abbrev Coeff (ι : Type) := WP × (Option (Fin 4) → ι → ι → ℝ)

abbrev Coeff.p (a : Coeff ι) : WP := a.1
abbrev Coeff.low (a : Coeff ι) := a.2

abbrev LinearEq (ι : Type) := X 4 → Coeff ι

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acceleration, principal terms on a pair of fields. -/
def WP.vel (p : WP) (u v : X 4 → E) (x : X 4) : E :=
  (∑ i, ∑ j, p.c i j • pds [i.succ, j.succ] u x) + ∑ i, (2 * p.d i) • pd i.succ v x

/-- Acceleration, principal terms on a single field. -/
def WP.acc (p : WP) (u : X 4 → E) (x : X 4) : E := p.vel u (pd 0 u) x

/-- First jet, using independent velocity. -/
def jet (u v : X 4 → E) (x : X 4) : Option (Fin 4) → E
  | none => u x
  | some i => Fin.cases (v x) (fun j => pd j.succ u x) i

variable [Fintype ι]

/-- Lower terms. -/
def Coeff.lower (a : Coeff ι) (Y : Option (Fin 4) → ι → E) (i : ι) : E :=
  ∑ k, ∑ j, a.low k i j • Y k j

/-- Acceleration on a pair of fields. -/
def Coeff.vel (a : Coeff ι) (u v : X 4 → ι → E) (x : X 4) : ι → E :=
  a.p.vel u v x + a.lower (jet u v x)

/-- Acceleration on a single field. -/
def Coeff.acc (a : Coeff ι) (u : X 4 → ι → E) (x : X 4) : ι → E :=
  a.vel u (pd 0 u) x

end

/-- Wave pair, valued in any space. -/
abbrev Pair (ι E : Type) := (ι → E) × (ι → E)

/-- Raw distributional state on the torus. -/
abbrev State (ι : Type) := Pair ι (D 3)

/-- First jet from a state. -/
def State.jet (u : State ι) : Option (Fin 4) → ι → D 3
  | none => u.1
  | some i => Fin.cases u.2 (fun j a => dp j (u.1 a)) i

/-- Fourier synthesis. -/
def State.value (u : State ι) (x : X 3) : Pair ι ℂ :=
  (fun i => syn (u.1 i) x, fun i => syn (u.2 i) x)

def slice (u : X 4 → E) (t : ℝ) (x : X 3) : E := u (X.cons t x)

def ofFields (u v : X 3 → ι → ℂ) : State ι :=
  (fun i => fc fun x => u x i, fun i => fc fun x => v x i)

def ofRealFields (u v : X 3 → ι → ℝ) : State ι :=
  ofFields (fun x i => u x i) (fun x i => v x i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
