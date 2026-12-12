module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift

/-!
# Horizontal disks of graded matrix frames

Local sections of the frame family follow a matrix exponential to first order.
The generator is the sum of a holomorphic-linear term of degree shift one and
its adjoint. The correction to the exponential has vanishing derivative and
Laplacian at the base point. The negative Laplacian of a real potential bounds
the squared Frobenius norm of the holomorphic generator.
-/

@[expose] public section

namespace OAI.Analysis

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type}

/-- The only possibly nonzero entries have row degree minus column degree equal to `k`. -/
abbrev HasDegreeShift (d : n → ℕ) (k : ℤ) (M : Matrix n n ℂ) : Prop :=
  NumberTheory.Transcendence.ShiftHomog (fun i => d i) (fun i => d i) k M

/-- A matrix with nonzero degree shift has zero trace. -/
lemma HasDegreeShift.trace_eq_zero [Fintype n] {d : n → ℕ} {k : ℤ} {M : Matrix n n ℂ}
    (h : HasDegreeShift d k M) (hk : k ≠ 0) : M.trace = 0 :=
  Finset.sum_eq_zero fun i _ => h (by simpa using hk.symm)

variable [DecidableEq n] [Fintype n]

/-- A unitary matrix that preserves the grading. -/
def IsGradedUnitary (d : n → ℕ) (u : GL n ℂ) : Prop :=
  HasDegreeShift d 0 u.val ∧ star u.val * u.val = 1

/-- A local frame section based at `g` whose exponential correction has
vanishing derivative and Laplacian. -/
def HasExponentialJet (frame : ℂ → Set (GL n ℂ)) (z : ℂ) (g : GL n ℂ)
    (M : Matrix n n ℂ) : Prop :=
  ∃ f : ℂ → GL n ℂ, f 0 = g ∧ (∀ᶠ w in 𝓝 0, f w ∈ frame (z + w)) ∧
    ContDiffAt ℝ 2 (fun w => (f w).val) 0 ∧
    let q := fun w => (f w).val * NormedSpace.exp (-(w • M + star (w • M)))
    fderiv ℝ q 0 = 0 ∧ Laplacian.laplacian q 0 = 0

/-- A horizontal family of graded frames on the closed unit disk, containing
the identity at the center. All matrix norms are Frobenius norms. -/
structure HorizontalMatrixDisk (d : n → ℕ) where
  frame : ℂ → Set (GL n ℂ)
  cost : ℂ → ℝ
  start : 1 ∈ frame 0
  compact : IsCompact {p : ℂ × GL n ℂ | ‖p.1‖ ≤ 1 ∧ p.2 ∈ frame p.1}
  nonempty {z} : ‖z‖ ≤ 1 → (frame z).Nonempty
  norm_det {z g} : ‖z‖ ≤ 1 → g ∈ frame z → ‖g.val.det‖ = 1
  mem_frame_iff {z g g'} : ‖z‖ ≤ 1 → g ∈ frame z → (g' ∈ frame z ↔ IsGradedUnitary d (g⁻¹ * g'))
  nonneg {z} : ‖z‖ ≤ 1 → 0 ≤ cost z
  smooth {z} : ‖z‖ ≤ 1 → ContDiffAt ℝ 2 cost z
  jet {z g} : ‖z‖ < 1 → g ∈ frame z →
    ∃ M, HasDegreeShift d 1 M ∧ ‖M‖ ^ 2 ≤ -Laplacian.laplacian cost z ∧
      HasExponentialJet frame z g M

end OAI.Analysis
