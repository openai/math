module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Projection to intertwiners. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

universe u

variable {n : ℕ} {E : Type} [NeZero n] {A B C : Word n E}

/-- Averaging (projection onto the intertwiners). -/
def average : Mat A B ℂ →ₗ[ℂ] Mat A B ℂ := allKit.proj

lemma intertwines_average (f : Mat A B ℂ) : Intertwines (average f) :=
  allKit.proj_mem f

lemma Intertwines.average {f : Mat A B ℂ} (hf : Intertwines f) : average f = f :=
  allKit.proj_of_mem hf

lemma average_mul_left {f : Mat B C ℂ} (hf : Intertwines f) (g : Mat A B ℂ) :
    average (f * g) = f * average g := allKit.proj_mul_left hf g

lemma average_mul_right (f : Mat B C ℂ) {g : Mat A B ℂ} (hg : Intertwines g) :
    average (f * g) = average f * g := allKit.proj_mul_right f hg

lemma average_invariant (g : D n E ℂ) (f : Mat A B ℂ) :
    average (rho B g * f * rho A g⁻¹) = average f := by
  refine allKit.proj_eq _ (intertwines_average f) ?_
  intro x hx
  change Intertwines x at hx
  rw [average, allKit.trace_proj f hx, Matrix.mul_assoc, hx]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← rho_mul, inv_mul_cancel, rho_one, Matrix.one_mul]

lemma invariant_average {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    (L : Mat A B ℂ →ₗ[ℂ] Y)
    (hL : ∀ g f, L (rho B g * f * rho A g⁻¹) = L f) (f : Mat A B ℂ) :
    L (average f) = L f := by
  apply (Module.Free.chooseBasis ℂ Y).eval_injective
  ext φ
  change (φ.comp L) (average f) = (φ.comp L) f
  obtain ⟨x, hx⟩ := exists_trace (φ.comp L)
  have hx' : Intertwines x := by
    intro g
    apply eq_of_trace
    intro u
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle _ _ x, Matrix.mul_assoc,
      Matrix.mul_assoc x (rho B g), ← hx, ← hx,
      LinearMap.comp_apply, LinearMap.comp_apply, ← hL g (u * _),
      Matrix.mul_assoc, Matrix.mul_assoc, ← rho_mul, mul_inv_cancel, rho_one, Matrix.mul_one]
  rw [hx, hx, Matrix.trace_mul_comm,
    average, allKit.trace_proj f hx', Matrix.trace_mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
