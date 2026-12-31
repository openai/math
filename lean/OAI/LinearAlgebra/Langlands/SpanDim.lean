module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.LinearAlgebra.Langlands.EvalDet

/-!
# Dimensions of spans of families
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands

variable (K : Type*) {V W ι J : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V]

/-- Finite rank of span of a family. Use in finite-dimensional situations. -/
def spanDim (v : ι → V) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range v))

variable {K} [AddCommGroup W] [Module K W]

lemma spanDim_le_iff [FiniteDimensional K V] (v : ι → V) (n : ℕ) :
    spanDim K v ≤ n ↔ Module.rank K (Submodule.span K (Set.range v)) ≤ n := by
  rw [← Submodule.finrank_eq_rank, Nat.cast_le]
  rfl

lemma spanDim_le_of_factor [FiniteDimensional K V] {v : ι → V} {w : J → W}
    (f : V →ₗ[K] W) (h : ∀ j, ∃ i, w j = f (v i)) :
    spanDim K w ≤ spanDim K v := by
  let V' := Submodule.span K (Set.range v)
  have hw : Submodule.span K (Set.range w) ≤ V'.map f := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := h j
    exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, hi.symm⟩
  exact (Submodule.finrank_mono hw).trans (Submodule.finrank_map_le ..)

lemma spanDim_map_le [FiniteDimensional K V] (f : V →ₗ[K] W) (v : ι → V) :
    spanDim K (fun i => f (v i)) ≤ spanDim K v :=
  spanDim_le_of_factor f (fun i => ⟨i, rfl⟩)

lemma spanDim_equiv (e : V ≃ₗ[K] W) (v : ι → V) :
    spanDim K (fun i => e (v i)) = spanDim K v := by
  rw [spanDim, spanDim, ← e.finrank_map_eq (Submodule.span K (Set.range v)),
    Submodule.map_span, ← Set.range_comp]
  rfl

lemma spanDim_field_pi {F L : Type*} [Field F] [Field L] [Finite J]
    (σ : F →+* L) (v : ι → J → F) :
    spanDim L (fun i j => σ (v i j)) = spanDim F v := by
  apply eq_of_forall_ge_iff
  intro n
  rw [spanDim_le_iff, spanDim_le_iff,
    rank_le_nat_iff_eval_det, rank_le_nat_iff_eval_det]
  refine forall_congr' fun y => forall_congr' fun x => ?_
  rw [← map_eq_zero σ, σ.map_det]
  rfl

end OAI.LinearAlgebra.Langlands
