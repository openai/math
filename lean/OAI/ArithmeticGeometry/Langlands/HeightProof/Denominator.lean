module

public import OAI.ArithmeticGeometry.Langlands.HeightProof.Operations
public import Mathlib.NumberTheory.NumberField.House

/-!
# Denominator ideal and archimedean estimates
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.HeightProof

open NumberTheory.Langlands

open NumberField Real Finset Height Module

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
variable {ι : Type} [Finite ι]

open Ideal

private lemma denominator {a n : 𝓞 E} {x : E} (hn : n ≠ 0) (hx : (n : E) * x = a) :
    ∃ I : Ideal (𝓞 E), span {n} = span {a, n} * I ∧
      ∀ y : 𝓞 E, y ∈ I ↔ IsIntegral ℤ (x * (y : E)) := by
  have h : span {a, n} ∣ span {n} :=
    Ideal.dvd_iff_le.mpr (span_mono (by simp))
  obtain ⟨I, hI⟩ := h
  refine ⟨I, hI, fun y => ?_⟩
  have hj : span {a, n} ≠ 0 :=
    left_ne_zero_of_mul (by rw [← hI]; simpa)
  rw [← span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, ← mul_dvd_mul_iff_left hj, ← hI,
    Ideal.dvd_iff_le, span_insert, Ideal.sup_mul, sup_le_iff, and_iff_left Ideal.mul_le_left,
    span_singleton_mul_span_singleton, span_singleton_le_iff_mem, mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    have : x * (y : E) = z := by
      apply mul_left_cancel₀ (show (n : E) ≠ 0 by exact_mod_cast hn)
      rw [← mul_assoc, hx]; exact_mod_cast hz
    rw [this]
    exact z.isIntegral_coe
  · intro hy
    refine ⟨⟨_, hy⟩, ?_⟩
    apply RingOfIntegers.ext
    change (a : E) * y = n * (x * y)
    rw [← mul_assoc, hx]

private lemma sup_two (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 1) (f 0) := by
  refine le_antisymm (ciSup_le ?_) (max_le (Finite.le_ciSup_of_le 1 le_rfl)
    (Finite.le_ciSup_of_le 0 le_rfl))
  intro i
  fin_cases i
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma weilHeight_denomIdeal (x : E) :
    ∃ I : Ideal (𝓞 E), I ≠ ⊥ ∧
      (∀ y : 𝓞 E, y ∈ I ↔ IsIntegral ℤ (x * (y : E))) ∧
      (log I.absNorm + ∑ σ : E →+* ℂ, log (max 1 ‖σ x‖)) = finrank ℚ E * weilHeight x := by
  obtain ⟨n, hn, -, ha⟩ := exists_nat_le_mulHeight₁ x
  let a : 𝓞 E := ⟨_, ha⟩
  have ha' : ((n : 𝓞 E) : E) * x = a := by push_cast; rfl
  obtain ⟨I, hI, hmem⟩ := denominator (Nat.cast_ne_zero.mpr hn) ha'
  have hnorm : (span {a, (n : 𝓞 E)}).absNorm * I.absNorm = n ^ finrank ℚ E := by
    rw [← map_mul, ← hI, absNorm_span_natCast, RingOfIntegers.rank]
  obtain ⟨haN, hiN⟩ := mul_ne_zero_iff.mp (hnorm ▸ pow_ne_zero _ hn)
  refine ⟨I, mt absNorm_eq_zero_iff.mpr hiN, hmem, ?_⟩
  have hlog : log (span {a, (n : 𝓞 E)}).absNorm + log I.absNorm = finrank ℚ E * log n := by
    rw [← log_mul (Nat.cast_ne_zero.mpr haN) (Nat.cast_ne_zero.mpr hiN),
      ← Nat.cast_mul, hnorm, Nat.cast_pow, log_pow]
  let y := ![a, (n : 𝓞 E)]
  have hy : (fun i => (y i : E)) = (n : E) • ![x, 1] := by
    ext i; fin_cases i <;> simp [y, ← ha']
  have nz : (fun i => (y i : E)) ≠ 0 := by rw [hy]; simp [hn]
  have hs (σ : E →+* ℂ) :
      log (⨆ i, ‖σ (y i)‖) = log n + log (max 1 ‖σ x‖) := by
    rw [← log_mul (Nat.cast_ne_zero.mpr hn) (by positivity), sup_two,
      mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
    simp [y, ← ha']
  rw [degree_mul, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight ![x, 1]
    (show (n : E) ≠ 0 from Nat.cast_ne_zero.mpr hn), ← hy, integral_formula nz,
    show Set.range y = {a, (n : 𝓞 E)} from Matrix.range_cons_cons_empty ..]
  simp_rw [hs]
  rw [sum_add_distrib, sum_const, card_univ, Embeddings.card, nsmul_eq_mul, ← hlog]
  abel

lemma house_le_weilHeight (x : E) :
    house x ≤ exp (finrank ℚ E * weilHeight x) := by
  rw [house_eq_sup']
  change _ ≤ (⟨exp _, (exp_pos _).le⟩ : NNReal)
  refine sup'_le _ _ fun σ _ => ?_
  obtain ⟨I, hI, -, eq⟩ := weilHeight_denomIdeal x
  refine (le_max_right 1 ‖σ x‖).trans ?_
  rw [← log_le_iff_le_exp (by positivity), ← eq]
  have hi : 1 ≤ (I.absNorm : ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hI))
  exact le_add_of_nonneg_of_le (log_nonneg hi) (single_le_sum
    (fun τ _ => log_nonneg (le_max_left 1 ‖τ x‖)) (mem_univ σ))

lemma weilHeight_le_house {x : E} (hx : IsIntegral ℤ x) :
    weilHeight x ≤ log (max 1 (house x)) := by
  obtain ⟨I, -, hI, eq⟩ := weilHeight_denomIdeal x
  have hi : I = ⊤ := (eq_top_iff_one I).mpr ((hI 1).mpr (by simpa))
  apply (mul_le_mul_iff_right₀ (deg_pos E)).mp
  rw [← eq, hi, absNorm_top, Nat.cast_one, log_one, zero_add,
    ← Embeddings.card E ℂ, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun σ _ => log_le_log (by positivity)
    (max_le_max le_rfl (norm_embedding_le_house x σ))

end OAI.ArithmeticGeometry.Langlands.HeightProof
