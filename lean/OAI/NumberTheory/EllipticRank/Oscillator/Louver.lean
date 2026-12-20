module
public import OAI.NumberTheory.EllipticRank.Oscillator.Buttonhole
public import OAI.NumberTheory.EllipticRank.Oscillator.Shutter
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Params
open NSA Growth Glaze
set_option synthInstance.maxSize 4096

open scoped Classical

variable (z : Params)

theorem grid_ext {M N : z.intGrid} (e : ∀ i j, M i j = N i j) : M = N := by
  standardize with e
  exact Matrix.ext e

@[internal] def slat (t : IPred z.coords) : z.intGrid :=
  ★(Matrix.diagonal (fun i => if t i then 1 else 0))

@[internal] def prism (σ : HPerm z.coords) : z.intGrid :=
  ★(Matrix.of fun i j => if σ.symm i = j then 1 else 0)

@[simp] theorem slat_val (t) (i j) :
    z.slat t i j = if i = j ∧ i ∈ t then 1 else 0 := by
  standardize
  rw [Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

@[simp] theorem prism_val (σ) (i j) :
    z.prism σ i j = if i = σ j then 1 else 0 := by
  standardize
  simp [Equiv.symm_apply_eq]

theorem slat_thin (t) : z.Thin (z.slat t) := by
  zstd z
  simp [pushZ]
  exact Guard.diagonal _ le_rfl (by intro; split <;> simp)

theorem prism_thin (σ) : z.Thin (z.prism σ) := by
  zstd z
  convert! Film.spin_guard σ.symm using 1
  ext; simp [Film.spin,pushZ]

@[simp] theorem slat_left (t) (M : z.intGrid) (i j) :
    (z.slat t * M) i j = if i ∈ t then M i j else 0 := by
  zstd z
  simp [Matrix.diagonal_mul]

@[simp] theorem slat_right (M : z.intGrid) (t) (i j) :
    (M * z.slat t) i j = if j ∈ t then M i j else 0 := by
  zstd z
  simp [Matrix.mul_diagonal]

@[simp] theorem prism_left (σ) (M : z.intGrid) (i j) :
    (z.prism σ * M) i j = M (σ⁻¹ i) j := by
  zstd z
  simp [Matrix.mul_apply]

@[simp] theorem prism_right (M : z.intGrid) (σ) (i j) :
    (M * z.prism σ) i j = M i (σ j) := by
  zstd z
  simp [Matrix.mul_apply,Equiv.symm_apply_eq]

@[simp] theorem intGrid_zero (i j) : (0 : z.intGrid) i j = 0 := by standardize; rfl
@[simp] theorem intGrid_one (i j) :
    (1 : z.intGrid) i j = if i = j then 1 else 0 := by
  standardize; simp [Matrix.one_apply]

@[simp] theorem intGrid_add (M N : z.intGrid) (i j) : (M+N) i j = M i j + N i j := by
  standardize; rfl

@[simp] theorem prism_one : z.prism 1 = 1 := z.grid_ext fun i j => by simp

@[simp] theorem prism_mul (σ τ) : z.prism (σ*τ) = z.prism σ * z.prism τ := by
  refine z.grid_ext fun i j => ?_
  rw [z.prism_right]
  simp

theorem prism_slat (σ : HPerm z.coords) (s t : IPred z.coords) (e : ∀ j, j ∈ s ↔ σ j ∈ t) :
    z.prism σ * z.slat s = z.slat t * z.prism σ := by
  refine z.grid_ext fun i j => ?_
  rw [z.slat_left,z.slat_right]
  by_cases h : i = σ j <;> simp [h,e]

end OAI.NumberTheory.RankCircuits.Square.Params
