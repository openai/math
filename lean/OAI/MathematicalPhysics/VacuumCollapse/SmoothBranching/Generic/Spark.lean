module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spark: a stationary-phase signal on pairs of polarization probes

One ray per probe; two polarizations on each ray. Pair their mixed action
signals (Cd4–5). After multiplying by the root frequency the leading value
is a complex nonzero Fresnel factor times the identity matrix. Keep track
of the derivative in an auxiliary slow direction (Cf).

`Spark E` groups oscillations with a phase in variables `ℝ×E`. The first
is *unscaled* slow time for the phase, but *scaled* slow time for the
amplitude and final real oscillation `drive`. This means differentiating
the oscillatory phase in slow time costs `K / K^r`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra
open scoped Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Real conformal transmission on polarization pairs. -/
def Stretch (T : M2) : Prop := ∃ c : ℝ, 0 < c ∧ Tᵀ * T = c • 1

/-- Conjugate the symbol to the receiving TT screen. -/
def send (T B : M2) : M2 := T * B * T⁻¹

section

variable (R : Type*) [Field R]

/-- Twice the symmetric tracefree part. -/
def stf : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := Mᵀ + M - M.trace • 1
  map_add' A B := by
    rw [Matrix.transpose_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c A := by
    simp only [Matrix.transpose_smul, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    rw [smul_sub, smul_add, smul_smul]

variable {R} (A : Matrix (Fin 2) (Fin 2) R)

lemma stf_apply : stf R A = Aᵀ + A - A.trace • 1 := rfl

lemma stf_transpose : stf R Aᵀ = stf R A := by
  rw [stf_apply, stf_apply, Matrix.transpose_transpose, Matrix.trace_transpose, add_comm A]

lemma stf_one : stf R 1 = 0 := by
  simp [stf_apply, two_smul]

end

structure Spark (E : Type*) where
  phase : ℝ × E → ℝ
  amp : Fin 2 → Fin 2 → Hy (ℝ × E → ℂ)
  c : ℂ

variable {E : Type*}

/-- Convert scaled to unscaled slow time. -/
def resize (r : ℕ) : Hy (ℝ × E → ℝ × E) := fun y => (y.1 / K ^ r, y.2)

namespace Spark

abbrev M2C := Matrix (Fin 2) (Fin 2) ℂ

variable (l : Spark E)

def drive (r : ℕ) (i j : Fin 2) : Hy (ℝ × E → ℝ) :=
  fun y => (oscillate K (l.phase ∘ resize r) (l.amp i j) y).re

def tag (r : ℕ) (B : M2) : M2C :=
  Matrix.of fun i j => l.c * Complex.I ^ r * B i j

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def slope (z : E) (v : ℝ × E) : Hy M2C :=
  Matrix.of fun i j => fderiv ℝ (l.amp i j) (0, z) v

/-- A pair signal through order `m`. `B` combines the two tags:
`B₁ᵀ + (-1)^r B₂`, where `B_i` act on the polarization amplitudes at
the two probes respectively.

A `Glow` only guarantees derivative information up through `m` at the
base point. Use with `m≥1`, usually `m≥2`. -/
structure Glow (m r : ℕ) (z : E) (B : M2) : Prop where
  re : l.c.re ≠ 0
  im : l.c.im ≠ 0
  cd : ContDiffAt ℝ m l.phase (0, z)
  zero : l.phase (0, z) = 0
  jet (i j) : JetAt .base m 1 (l.amp i j) (0, z)
  value (i j) : Limit (l.amp i j (0, z)) (l.c * (1 : M2C) i j)
  clean (v : E) : Limit (stf ℂ (l.slope z (0, v))) 0
  slow : Limit (stf ℂ (l.slope z (1, 0))) (stf ℂ (l.tag r B))
  slow' : 0 < r → Limit (l.slope z (1, 0)) (l.tag r B)

end Spark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
