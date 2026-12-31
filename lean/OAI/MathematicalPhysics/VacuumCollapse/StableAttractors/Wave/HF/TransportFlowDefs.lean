module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Single-sign transport: setup

Symbols on the cosphere, represented as homogeneous functions on spatial
phase space (value at zero ignored). `Flow` packages a Hamiltonian
and a fiber transport generator; `Reg` the homogeneous/periodic regularity;
`wt` is transport on spatial half-density amplitudes at a specified Sobolev
level.

This will apply to each of the two wave signs in `Basic`. See `Shift`,
`Flow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ray Torus
open scoped Matrix.Norms.Elementwise

variable {ι E : Type} {d : ℕ}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodic homogeneous symbol on punctured phase space. -/
structure Hom (m : ℝ) (a : Phase d → E) : Prop where
  per (ξ : X d) : ξ ≠ 0 → Per fun x => a (x, ξ)
  dil (c : ℝ) (hc : 0 < c) (z : Phase d) (hz : z.2 ≠ 0) : a (Ray.dil c z) = c ^ m • a z

/-- Cosphere regularity `k`, degree `m`. -/
structure Cos (k : ℕ∞) (m : ℝ) (a : Phase d → E) : Prop extends Hom m a where
  cat (z : Phase d) : z.2 ≠ 0 → CAt k a z

/-- Joint regularity in time and phase. -/
structure TCos (I : Set ℝ) (k : ℕ∞) (m : ℝ) (a : ℝ → Phase d → E) : Prop where
  hom : ∀ t ∈ I, Hom m (a t)
  cat : ∀ t ∈ I, ∀ z : Phase d, z.2 ≠ 0 → CAt k (Function.uncurry a) (t, z)

/-- Class of cosphere test functions used in defect functionals. -/
abbrev Obs (a : Phase d → E) : Prop := Cos 24 0 a

end

abbrev EndMat (ι : Type) := Matrix ι ι ℂ

/-- Real degree-one Hamiltonian and complex zeroth-order transport. -/
structure Flow (d : ℕ) (ι : Type) where
  p : ℝ → Phase d → ℝ
  b : ℝ → Phase d → EndMat ι

namespace Flow

variable (F : Flow d ι)

/-- Hamiltonian trajectory. -/
def ray (s t : ℝ) (z : Phase d) : Phase d :=
  Ode.flow (fun r => Ray.hamil (F.p r)) s t z

variable [Fintype ι] [DecidableEq ι]

/-- Regularity hypothesis on a flow. -/
structure Reg (k : ℕ∞) (I : Set ℝ) : Prop where
  p : TCos I (k+1) 1 F.p
  b : TCos I k 0 F.b

/-- Fiber transport along a ray. -/
def fiber (s t : ℝ) (z : Phase d) : EndMat ι :=
  Ode.flow (fun r U => F.b r (F.ray s r z) * U) s t 1

/-- Transport at level j. -/
def wt (j s t : ℝ) (z : Phase d) : EndMat ι :=
  ((freq (F.ray s t z) / freq z) ^ j) • F.fiber s t z

/-- Backward-observable map at level j. -/
def pull (j s t : ℝ) (A : Phase d → EndMat ι) : Phase d → EndMat ι :=
  fun z => star (F.wt j s t z) * A (F.ray s t z) * F.wt j s t z

end Flow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
