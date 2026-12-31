module

public import OAI.AlgebraicGeometry.Langlands.Stability.Steps
public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
import OAI.AlgebraicGeometry.Langlands.Stability.Weight
import OAI.AlgebraicGeometry.Langlands.Stability.Residue
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Degrees of wild steps and Cartesian criterion from leading terms. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {p : ℕ} [Fact p.Prime]

section fields
open Polynomial

variable {F L : Type} [Field F] [Field L] [Algebra F L]

lemma fixed_base (F : Type) [Field F] [Algebra F L] [CharP L p] {x : L}
    (h : x ^ p = x) : x ∈ (⊥ : IntermediateField F L) :=
  (show (⊥ : Subfield L) ≤ (⊥ : IntermediateField F L).toSubfield from bot_le)
    ((Subfield.mem_bot_iff_pow_eq_self L p).mpr h)

variable [FiniteDimensional F L]

lemma Wild.degree_le (h : Wild p F L) : finrank F L ≤ p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨x, hx, _, e⟩ := h
  have : ∃ q : F[X], q.natDegree = p ∧ aeval x q = 0 := by
    simp only [mem_bot] at e
    rcases e with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨X ^ p - C t, ?_, by simp [ht]⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      omega
    · refine ⟨X ^ p - X - C t, ?_, by simp [ht]⟩
      have ha : ((X : F[X]) ^ p - X).natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp]
      rw [natDegree_sub_eq_left_of_natDegree_lt, ha]
      rw [natDegree_C, ha]
      omega
  obtain ⟨q, hd, hq⟩ := this
  have hn : q ≠ 0 := by rintro rfl; rw [natDegree_zero] at hd; omega
  rw [← finrank_top', ← hx, adjoin.finrank (Algebra.IsIntegral.isIntegral x), ← hd]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hq) hn

variable [CharP F p]

private lemma trace_frob (x : L) :
    Algebra.trace F L (x ^ p) = Algebra.trace F L x ^ p := by
  by_cases h : Algebra.IsSeparable F L
  · apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_pow (algebraMap F _), trace_eq_sum_embeddings, trace_eq_sum_embeddings, sum_pow_char]
    simp_rw [map_pow]
  · simp [Algebra.trace_eq_zero_of_not_isSeparable h, (Fact.out : p.Prime).ne_zero]

lemma WildRoot.dvd {x : L} (h : WildRoot p F x) : p ∣ finrank F L := by
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  let d := finrank F L
  let D : L → L := fun y ↦ d * y - algebraMap F L (Algebra.trace F L y)
  have power : D x ^ p = D (x ^ p) := by
    unfold D
    rw [sub_pow_char, mul_pow, trace_frob, map_pow, ← frobenius_def p (d : L), map_natCast]
  have van {y} (hy : y ∈ (⊥ : IntermediateField F L)) : D y = 0 := by
    obtain ⟨a, rfl⟩ := mem_bot.mp hy
    simp [D, Algebra.trace_algebraMap, nsmul_eq_mul, d]
  have base : D x ∈ (⊥ : IntermediateField F L) := by
    rcases h.2 with hx|hx
    · rw [van hx] at power
      have hz : D x = 0 := by_contra fun h0 ↦ pow_ne_zero p h0 power
      rw [hz]
      exact zero_mem _
    · have he : D (x ^ p - x) = D (x ^ p) - D x := by
        simp [D, mul_sub, sub_sub_sub_comm]
      exact fixed_base F (power.trans (sub_eq_zero.mp (he.symm.trans (van hx))))
  by_contra hn
  have hd : (d : L) ≠ 0 := (CharP.cast_eq_zero_iff L p d).not.mpr hn
  have hm : (d : L) * x ∈ (⊥ : IntermediateField F L) := by
    simpa [D] using add_mem base
      ((⊥ : IntermediateField F L).algebraMap_mem (Algebra.trace F L x))
  apply h.1
  simpa [← mul_assoc, hd] using mul_mem (IntermediateField.inv_mem _ (IntermediateField.natCast_mem _ d)) hm

lemma Wild.degree (h : Wild p F L) : finrank F L = p := by
  apply le_antisymm h.degree_le
  obtain ⟨_, _, hx⟩ := h
  exact Nat.le_of_dvd finrank_pos hx.dvd

end fields

variable {F L : Type} [NormedField F] [NormedField L] [NormedAlgebra F L]
  [IsUltrametricDist F] [IsUltrametricDist L] [FiniteDimensional F L] [CharP F p]

lemma unit_closer (hd : finrank F L ≤ p) (hc : ¬Cartesian F L)
    {x : L} (hx : ‖x‖ ≤ 1) (t : F)
    (ht : ‖x ^ p - algebraMap F L t‖ < 1 ∨ ‖(x ^ p - x) - algebraMap F L t‖ < 1) :
    ∃ y : F, ‖x - algebraMap F L y‖ < 1 := by
  obtain ⟨a, ha⟩ := lifts_of_mem hx
  rw [← ha.mem_bot F]
  by_contra h
  have hw : WildRoot p (Res F) a := by
    refine ⟨h, ?_⟩
    rw [(ha.pow p).mem_bot F, ((ha.pow p).sub ha).mem_bot F]
    exact ht.imp (fun e ↦ ⟨t, e⟩) (fun e ↦ ⟨t, e⟩)
  have := finite_res F L
  have := charP_res F p
  exact hc (cartesian_of_residue (Module.finBasis (Res F) (Res L)).linearIndependent
    (by rw [Fintype.card_fin]; exact hd.trans (Nat.le_of_dvd finrank_pos hw.dvd)))

lemma power_closer (hd : finrank F L ≤ p) (hc : ¬Cartesian F L)
    {x : L} {t : F} (ht : ‖x ^ p - algebraMap F L t‖ < ‖x‖ ^ p) :
    ∃ y : F, ‖x - algebraMap F L y‖ < ‖x‖ := by
  have hp : 0 < ‖x‖ ^ p := (norm_nonneg _).trans_lt ht
  have hx : 0 < ‖x‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg x), zero_pow (Fact.out : p.Prime).ne_zero] at hp
    exact lt_irrefl _ hp
  have e : ‖x‖ ^ p = ‖t‖ := by
    rw [← norm_pow] at ht
    simpa using (nclose ht).symm
  obtain ⟨c, hc'⟩ : ∃ c : F, ‖x‖ = ‖c‖ := by
    by_contra h
    exact hc (cartesian_of_weight hd x h ⟨t, e⟩)
  let b := algebraMap F L c
  have he : ‖b‖ = ‖x‖ := by simp [b, hc']
  have hn : b ≠ 0 := norm_pos_iff.mp (by rwa [he])
  obtain ⟨y, hy⟩ := unit_closer hd hc (x := x / b)
    (by rw [norm_div, he, div_self hx.ne']) (t / c ^ p) (.inl (by
      rw [map_div₀, map_pow, div_pow, ← sub_div, norm_div, norm_pow, he, div_lt_one hp]
      exact ht))
  refine ⟨c * y, ?_⟩
  rw [map_mul]
  rwa [div_sub' hn, norm_div, he, div_lt_one hx] at hy

end OAI.AlgebraicGeometry.Langlands.Stability
