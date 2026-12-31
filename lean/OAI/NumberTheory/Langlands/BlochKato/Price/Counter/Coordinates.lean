module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.BigOperators

/-!
# Pivoted coordinate functionals

Finite family of vectors: reconstruction by linear coordinate functionals,
with analysis matrix bounded by 1.
Used at width zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
variable {k V ι : Type} [NormedField k] [AddCommGroup V] [Module k V]

structure Coordinates (s : Finset ι) (q : ι → V) (u : ι → V →ₗ[k] k) : Prop where
  bounded (i) : i ∈ s → ∀ j ∈ s, ‖u i (q j)‖ ≤ 1
  expand (j) : j ∈ s → ∑ i ∈ s, u i (q j) • q i = q j

variable (sep : ∀ x : V, x ≠ 0 → ∃ f : V →ₗ[k] k, f x ≠ 0)

include sep in
private lemma top_slot {s : Finset ι} {q : ι → V} {i}
    (hi : i ∈ s) (ne : q i ≠ 0) :
    ∃ z ∈ s, ∃ f : V →ₗ[k] k, f (q z) = 1 ∧ ∀ j ∈ s, ‖f (q j)‖ ≤ 1 := by
  obtain ⟨f, hf⟩ := sep _ ne
  obtain ⟨z, hz, h⟩ := s.exists_max_image (fun j => ‖f (q j)‖) ⟨i, hi⟩
  have pos := (norm_pos_iff.mpr hf).trans_le (h i hi)
  refine ⟨z, hz, (f (q z))⁻¹ • f, inv_mul_cancel₀ (norm_pos_iff.mp pos), fun j hj => ?_⟩
  simpa [norm_mul, inv_mul_le_iff₀ pos] using h j hj

variable [IsUltrametricDist k]

include sep in
theorem coordinates (s : Finset ι) (q : ι → V) : ∃ u : ι → V →ₗ[k] k, Coordinates s q u := by
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases zero : ∀ i ∈ s, q i = 0
    · exact ⟨fun _ => 0, by constructor <;> simp +contextual [zero]⟩
    push Not at zero
    obtain ⟨_, hi, ne⟩ := zero
    obtain ⟨z, hz, f, fz, hf⟩ := top_slot sep hi ne
    let t := s.erase z
    let r : V →ₗ[k] V := .id - f.smulRight (q z)
    have rz : r (q z) = 0 := by simp [r, fz]
    obtain ⟨v, hv⟩ := ih t (Finset.erase_ssubset hz) (fun j => r (q j))
    let g (i) := (v i).comp r
    let a := f - ∑ i ∈ t, f (q i) • g i
    let u := Function.update g z a
    have gz (i) : g i (q z) = 0 := by simp [g, rz]
    have gb (i) (hi : i ∈ t) (j) (hj : j ∈ s) : ‖g i (q j)‖ ≤ 1 := by
      by_cases h : j = z
      · rw [h, gz]; simp
      exact hv.bounded i hi j (Finset.mem_erase.mpr ⟨h, hj⟩)
    refine ⟨u, ?_, ?_⟩
    · intro i hi j hj
      rw [show u i = if i = z then a else g i by simp [u, Function.update]]
      split
      · simp only [a, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf _ hj) ?_)
        rw [norm_neg]
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro l hl
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf l (Finset.mem_of_mem_erase hl))).trans (gb l hl j hj)
      · exact gb i (Finset.mem_erase.mpr ⟨by assumption, hi⟩) j hj
    · intro j hj
      have e : ∑ i ∈ t, g i (q j) • r (q i) = r (q j) := by
        by_cases h : j = z
        · simp [h, gz, rz]
        exact hv.expand j (Finset.mem_erase.mpr ⟨h, hj⟩)
      rw [← Finset.add_sum_erase _ _ hz]
      have ueq (i) (hi : i ∈ t) : u i = g i :=
        Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      rw [Finset.sum_congr rfl (fun i hi => congrArg (fun l : V →ₗ[k] k =>
        l (q j) • q i) (ueq i hi)), show u z = a by simp [u]]
      change ∑ i ∈ t, g i (q j) • (q i - f (q i) • q z) =
        q j - f (q j) • q z at e
      simp only [smul_sub, Finset.sum_sub_distrib, ← mul_smul] at e
      simp only [a, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, sub_smul, Finset.sum_smul]
      rw [sub_add_eq_add_sub, add_sub_assoc]
      simp only [mul_comm] at e ⊢
      rw [e]
      exact add_sub_cancel ..

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
