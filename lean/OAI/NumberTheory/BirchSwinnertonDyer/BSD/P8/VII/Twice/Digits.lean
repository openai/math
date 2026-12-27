module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Impl
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII.Twice

private def maxZ (k : Fin 4 → ℤ) : ℕ :=
  max (max (k 0).natAbs (k 1).natAbs) (max (k 2).natAbs (k 3).natAbs)

private def Cert (k : Fin 4 → ℤ) (a b i : ℕ) : Prop :=
  let n := maxZ (δ^[6] k)
  0 < b ∧ b * 2^a ≤ n ∧ n ≤ (b+1)*2^a ∧
  2^i ≤ b^2048 ∧ (b+1)^2048 ≤ 2^(i+1)

private theorem one : Cert plus 3222 593306 39277 := by unfold Cert; decide +kernel
private theorem two : Cert minus 148760 756296 39994 := by unfold Cert; decide +kernel

open Real

private theorem size_eq (k) : size k = maxZ k := by
  simp [maxZ]
  apply le_antisymm
  · rw [size, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change |(k i : ℝ)| ≤ _
    fin_cases i <;> simp
  · simp only [max_le_iff, le_size, and_self]

private theorem logle {m n : ℕ} (pos : 0 < m) (h : m ≤ n) :
    log m ≤ log n := log_le_log (by exact_mod_cast pos) (by exact_mod_cast h)

private theorem log352 : 2048 * log 352 ≤ 17325 * log 2 := by
  have := logle (by positivity) (show 352^2048 ≤ 2^17325 from by decide +kernel)
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow] at this
  norm_cast at this

private theorem Cert.logs {k a b i} (h : Cert k a b i) :
    (a + i/2048) * log 2 ≤ log (size (δ^[6] k)) ∧
    log (size (δ^[6] k)) ≤ (a + (i+1)/2048) * log 2 := by
  rw [size_eq]
  obtain ⟨p,e,f,g,h⟩ := h
  have pos : 0 < b * 2 ^ a := by positivity
  obtain ⟨e,f,g,h⟩ := And.intro (logle pos e) (And.intro (logle (pos.trans_le e) f)
    (And.intro (logle (by positivity) g) (logle (by positivity) h)))
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at e f
  simp only [Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at e f g h
  constructor <;> linarith

variable {F : Type} [Field F] [NumberField F] (H : Canonical F)
variable (stable : ∀ (x : J.pts F) k, Model x k → Prim k → Prim (δ k))
include stable

private theorem times {x : J.pts F} {k} (m : Model x k) (p : Prim k) (n : ℕ) :
    Model (2^n • x) (δ^[n] k) ∧ Prim (δ^[n] k) := by
  induction n with
  | zero => simp [m,p]
  | succ n ih =>
    rw [pow_succ', mul_smul, Function.iterate_succ_apply']
    exact ⟨ih.1.doubled, stable _ _ ih.1 ih.2⟩

private theorem bounds {x : J.pts F} {k a b i} (h : Cert k a b i) (m : Model x k) (p : Prim k) :
    (a + i/2048 - 1/3) * log 2 ≤ 4096 * H.h x ∧
    4096 * H.h x ≤ (a + (i+1)/2048 + 17325/2048/3) * log 2 := by
  obtain ⟨e,f⟩ := times stable m p 6
  have := sharpen H stable e f
  rw [H.nsmul] at this
  push_cast at this
  constructor <;> linarith [h.logs, log352]

open Parabola

theorem hP : H.h P ∈ Set.Icc 0.54843322 0.54896691 := by
  have := bounds H stable one model_P prim_plus
  push_cast at this
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem hU {t : F} (ht : t^2 = 41) : H.h (R t - R (-t)) ∈ Set.Icc 25.17721667 25.17775037 := by
  have := bounds H stable two (model_U ht) prim_minus
  push_cast at this
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
end BSD.P8.VII.Twice

namespace BSD.P8.VII.Twice

open NumberField Module

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

open Polynomial in
theorem discr41 (dim : finrank ℚ F = 2)
    {t : F} (ht : t^2 = 41) {τ : Gal(F/ℚ)} (ne : τ ≠ 1) (e : τ t = -t) :
    NumberField.discr F = 41 := by
  classical
  have tr (x : 𝓞 F) : (Algebra.trace ℤ _ x : F) = (x:F) + τ x := by
    have h : Algebra.trace ℚ F x = (Algebra.trace ℤ _ x : ℚ) := Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x
    have hg : Finset.univ = ({1,τ} : Finset _) :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        simp [ne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, dim])).symm
    rw [← map_intCast (algebraMap ℚ F)]
    rw [← h, trace_eq_sum_automorphisms, hg]
    simp [ne.symm]
  have ha : IsIntegral ℤ ((1+t)/2) := by
    refine ⟨X^2-X-10, ?_, ?_⟩
    · rw [Monic, leadingCoeff, show (X^2-X-10:ℤ[X]).natDegree = 2 by compute_degree!]
      compute_degree!
    simp
    linear_combination ht / 4
  let v : Fin 2 → 𝓞 F := ![1, ⟨_,ha⟩]
  have disc : Algebra.discr ℤ v = 41 := by
    apply Int.cast_injective (α := F)
    simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, tr, v, e, map_ofNat]
    linear_combination ht
  -- Discriminant formula (as in GramIndex).
  let b : Basis (Fin 2) ℤ (𝓞 F) := (RingOfIntegers.basis F).reindex <|
    Fintype.equivOfCardEq ((finrank_eq_card_basis (integralBasis F)).symm.trans
      (dim.trans (Fintype.card_fin _).symm))
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [b.toMatrix_map_vecMul, disc, NumberField.discr_eq_discr] at h
  have u : IsUnit (b.toMatrix v).det := (show Prime (41:ℤ) by norm_num; decide).squarefree _
    (by rw [h, ← sq]; exact dvd_mul_right ..)
  apply Eq.trans _ h.symm
  rcases Int.isUnit_iff.mp u with a|a <;> simp [a]

end BSD.P8.VII.Twice

end OAI.NumberTheory.BirchSwinnertonDyer
