module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo

/-!
# Power spectra of regular fields (definitions)

Used in the window solver.
Use along with `Scale.RegT` for a regular sequence on the torus:
smooth through all fixed orders, periodic, derivatives moderate.
Finite derivatives at each index suffice.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Torus

variable {d : ℕ} {E : Type*}

/-- Normalized root-mean-square on the torus. -/
def n2t [Norm E] (f : X d → E) : ℝ :=
  norm2 (μ d) f

/-- Slice along the distinguished coordinate (optical U in the window solver). -/
def atU (u : ℝ) (f : X (d + 1) → E) : X d → E :=
  fun x => f (X.cons u x)

/-- Constant extension in the distinguished coordinate. -/
def overU (f : X d → E) : X (d + 1) → E :=
  fun x => f (X.tail x)

/-- Projection of a lattice frequency to spatial frequencies. -/
def tailZ (k : Z (d + 1)) : Z d :=
  fun i => k i.succ

/-- Cast a real field to complex values. -/
def cx (f : E → ℝ) : E → ℂ := fun x => f x

end Torus

namespace Scale

open Torus

variable (K : Scale) {d : ℕ}

/-- Power spectrum: frequencies with non-negligible Fourier coefficient.
Like other spectra, for complex fields this need not be symmetric. -/
def Spec (f : ℋ (X d → ℂ)) (k : ℋ (Z d)) : Prop :=
  ¬ K.Negl (fc f k)

variable {E : Type} [Norm E]

/-- Negligible field (tests on values only; same on derivatives for regular fields). -/
def VanishT (f : ℋ (X d → E)) : Prop :=
  ∀ x : ℋ (X d), K.Negl (f x)

/-- L² bound on a field. -/
def L2T (b : ℝ) (f : ℋ (X d → E)) : Prop :=
  K.Bd b (n2t f)

/-- Pointwise bound on a field. -/
def SupT (b : ℝ) (f : ℋ (X d → E)) : Prop :=
  ∀ x : ℋ (X d), K.Bd b (f x)

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
