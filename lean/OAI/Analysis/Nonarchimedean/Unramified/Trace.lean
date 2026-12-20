module

public import OAI.Analysis.Nonarchimedean.Unramified.Extension
public import OAI.RingTheory.Frobenius.MonomialBound
public import OAI.RingTheory.Frobenius.FieldExtension

/-!
# Trace bounds and p-bases on unramified levels

The trace is contractive. Faithfulness on the residue field gives the
reverse bound after multiplication by a suitable integral element,
by quantitative independence of field automorphisms. In particular
some integral element has trace one.

Separability preserves a p-basis. Applying the trace estimates coefficient
by coefficient preserves any bound on the distortion of its p-monomials.
-/

public section

namespace OAI.Analysis.Nonarchimedean.Unramified.IsLevel

section Trace

variable {Z : Type*} [NormedField Z] [IsUltrametricDist Z] {D M : Subfield Z}
  [Fact (D ≤ M)] [CompleteSpace D] (hm : IsLevel D M)

include hm

/-- Artin independence with a norm bound at the identity automorphism,
using separateness on residues. -/
private theorem artin (s : Finset Gal(M/D)) (hs : 1 ∈ s)
    (c : Gal(M/D) → M) : ∃ y, ‖y‖ ≤ 1 ∧ ‖c 1‖ ≤ ‖∑ σ ∈ s, c σ * σ y‖ := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases h : ∃ τ ∈ s, τ ≠ 1
    swap
    · push Not at h
      have : s = {1} := Finset.ext fun τ =>
        (show τ ∈ s ↔ τ = 1 from ⟨h τ, by rintro rfl; exact hs⟩).trans
          Finset.mem_singleton.symm
      exact ⟨1, norm_one.le, by simp [this]⟩
    obtain ⟨τ, hτ, hne⟩ := h
    obtain ⟨x, hx, hx'⟩ := hm.faithful_on_residue τ hne
    obtain ⟨y, hy, hy'⟩ := ih (s.erase τ) (Finset.erase_ssubset hτ)
      (Finset.mem_erase.mpr ⟨hne.symm, hs⟩)
      (fun σ => c σ * (τ x - σ x))
    have he : ‖c 1‖ ≤
        ‖τ x * (∑ σ ∈ s, c σ * σ y) - ∑ σ ∈ s, c σ * σ (x * y)‖ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [norm_mul, AlgEquiv.one_apply, hx', mul_one] at hy'
      apply hy'.trans
      apply le_of_eq
      congr 1
      rw [Finset.sum_erase_eq_sub hτ]
      rw [sub_self, mul_zero, zero_mul, sub_zero]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
    rw [sub_eq_add_neg] at he
    have hh := he.trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul, hm.norm_map, norm_neg, le_max_iff] at hh
    rcases hh with h | h
    · exact ⟨_, hy, h.trans (mul_le_of_le_one_left (norm_nonneg _) hx)⟩
    · exact ⟨x * y, (norm_mul _ _).le.trans
        ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy), h⟩

theorem norm_trace_le (x : M) : ‖Algebra.trace D M x‖ ≤ ‖x‖ := by
  have := hm.finite
  have := hm.galois
  rw [← norm_algebraMap' M, trace_eq_sum_automorphisms]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (norm_nonneg _) fun σ _ => (hm.norm_map σ x).le

theorem exists_norm_le_trace_mul (x : M) :
    ∃ y, ‖y‖ ≤ 1 ∧ ‖x‖ ≤ ‖Algebra.trace D M (x * y)‖ := by
  have := hm.finite
  have := hm.galois
  obtain ⟨y, hy, he⟩ := hm.artin _ (Finset.mem_univ _) (fun σ => σ x)
  refine ⟨y, hy, ?_⟩
  conv_rhs => rw [← norm_algebraMap' M, trace_eq_sum_automorphisms]
  simpa only [map_mul, AlgEquiv.one_apply] using he

theorem exists_trace_one : ∃ y : M, ‖y‖ ≤ 1 ∧ Algebra.trace D M y = 1 := by
  obtain ⟨y, hy, he⟩ := hm.exists_norm_le_trace_mul 1
  rw [norm_one, one_mul] at he
  refine ⟨(Algebra.trace D M y)⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ he)).trans hy
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le he))]

theorem exists_sum_one [Fintype Gal(M/D)] : ∃ y : M, ‖y‖ ≤ 1 ∧ (∑ σ : Gal(M/D), σ y) = 1 := by
  have := hm.finite
  have := hm.galois
  obtain ⟨y, hy, he⟩ := hm.exists_trace_one
  refine ⟨y, hy, ?_⟩
  have h := (trace_eq_sum_automorphisms (K := D) y).symm
  rw [he, map_one] at h
  exact Eq.trans (Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)) h

end Trace

/-! ## Extending p-bases -/

open OAI.RingTheory.Frobenius

variable {Z : Type*} [NormedField Z] {D M : Subfield Z} [Fact (D ≤ M)]
variable {ι : Type*} [Finite ι] {p : ℕ} [Fact p.Prime] [CharP Z p] {b : ι → D}
variable (hm : IsLevel D M)

include hm

theorem isPBasis (hb : IsPBasis p b) :
    IsPBasis p (algebraMap D M ∘ b) := by
  have := hm.galois
  exact hb.of_isSeparable M

private theorem trace_pow (x : M) : Algebra.trace D M (x ^ p) = (Algebra.trace D M x) ^ p := by
  have := hm.galois
  have := hm.finite
  apply (algebraMap D M).injective
  rw [trace_eq_sum_automorphisms, map_pow, trace_eq_sum_automorphisms, sum_pow_char]
  exact Finset.sum_congr rfl fun _ _ => map_pow ..

private theorem trace_pSum (c : (ι → Fin p) → M) :
    Algebra.trace D M (pSum p (algebraMap D M ∘ b) c) =
      pSum p b (fun e => Algebra.trace D M (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, pSum_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Function.comp_def, ← map_pMonomial, mul_comm, ← Algebra.smul_def, map_smul,
    trace_pow hm, smul_eq_mul, mul_comm]

/--
The same distortion and p-basis bounds work on a level. For each desired
coefficient, test it via trace of a multiple without losing norm.
-/
theorem pMonomialBound [IsUltrametricDist Z] [CompleteSpace D]
    {a : ℝ} (hb : PMonomialBound p b a) : PMonomialBound p (algebraMap D M ∘ b) a := by
  intro c e
  obtain ⟨y, hy, h⟩ := hm.exists_norm_le_trace_mul (c e)
  rw [mul_comm] at h
  have hz := hb (fun i => Algebra.trace D M ((y • c) i)) e
  rw [← trace_pSum hm, pSum_smul] at hz
  refine le_trans ?_ (hz.trans ?_)
  · rw [norm_mul, norm_pow, norm_mul, norm_pow, Function.comp_def,
      ← map_pMonomial, norm_algebraMap']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (norm_nonneg _)
  · refine mul_le_mul_of_nonneg_left ((hm.norm_trace_le _).trans ?_) hb.pos.le
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

end OAI.Analysis.Nonarchimedean.Unramified.IsLevel
