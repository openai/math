module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.FRep.UOpsMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Maximal-trace test for scalar action -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Matrix

open scoped ComplexOrder in
private lemma matrix_test {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hu : Mᴴ * M = 1) {c : ℂ} (hc : ‖c‖ = 1) (ht : M.trace = c * n) :
    M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff,
    conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    sub_mul, mul_sub, mul_sub, hu]
  simp [ht]
  rw [← mul_assoc, mul_comm _ c, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  simp

variable {G : Type*} [Group G] [TopologicalSpace G] {X : FRep ℂ G} {g : G}

lemma scalar_traceTest (hu : X.UNITARY) {c : ℂ} (hc : ‖c‖ = 1)
    (ht : X.char g = c * X.dim) : X.ρ g = c • (1 : Module.End ℂ X) := by
  obtain ⟨n,b,hb⟩ := hu.exists_basis
  apply (LinearMap.toMatrix b b).injective
  rw [map_smul, LinearMap.toMatrix_one]
  apply matrix_test _ hc
  · rw [← LinearMap.trace_eq_matrix_trace]
    simpa [FRep.char, FRep.dim, Module.finrank_eq_card_basis b] using ht
  · rw [← hb, ← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel, map_one, LinearMap.toMatrix_one]

lemma trivial_traceTest (hu : X.UNITARY) (ht : X.char g = X.dim) : X.ρ g = 1 := by
  simpa using scalar_traceTest hu (g := g) norm_one (by simpa using ht)

end OAI.NumberTheory.Langlands.BlochKato.GCC
