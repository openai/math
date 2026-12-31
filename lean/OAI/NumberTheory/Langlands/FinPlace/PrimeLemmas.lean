module

public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.FinPlace.Prime
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Atom masses and support in `FinPlace.primeLambda`. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FinPlace
open _root_.MeasureTheory Set Topology ArithmeticIntersections.Price Multiplicative

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
  {i j : ℤ} {g : Gal(K/ℚ)}

theorem pitchPoint_one : v.pitchPoint 0 1 = 1 := by
  simp only [pitchPoint, Int.cast_zero, zero_mul, ofAdd_zero, Prod.mk_one_one]

theorem pitchPoint_mul (h : Gal(K/ℚ)) :
    v.pitchPoint (i+j) (g*h) = v.pitchPoint i g * v.pitchPoint j h := by
  simp only [pitchPoint, Int.cast_add, add_mul, ofAdd_add, Prod.mk_mul_mk]

theorem pitchPoint_inv :
    v.pitchPoint (-j) g⁻¹ = (v.pitchPoint j g)⁻¹ := by
  simp only [pitchPoint, Int.cast_neg, neg_mul, ofAdd_neg, Prod.inv_mk]

theorem pitchPoint_inj {h : Gal(K/ℚ)} :
    v.pitchPoint i g = v.pitchPoint j h ↔ i = j ∧ g = h := by
  rw [pitchPoint, pitchPoint, Prod.mk.injEq, Equiv.apply_eq_iff_eq,
    mul_left_inj' (logPrime_pos v.p).ne', Int.cast_inj]

theorem pitchPoint_eq_one :
    v.pitchPoint j g = 1 ↔ j = 0 ∧ g = 1 := by
  simpa only [pitchPoint_one] using v.pitchPoint_inj (i := j) (j := 0) (g := g) (h := 1)

theorem pitchEmbedding :
    IsClosedEmbedding (Function.uncurry v.pitchPoint) :=
  ((Homeomorph.mulRight₀ _ (logPrime_pos v.p).ne').isClosedEmbedding.comp
    Int.isClosedEmbedding_coe_real).prodMap IsClosedEmbedding.id

theorem finite_pitch {s} (hs : IsCompact s) :
    ((Function.uncurry v.pitchPoint) ⁻¹' s).Finite :=
  (v.pitchEmbedding.isCompact_preimage hs).finite_of_discrete

variable [IsGalois ℚ K]

theorem coeff_pitch (j : ℤ) (g h : Gal(K/ℚ)) :
    coeff v j g h = v.pitchWeight j (g⁻¹ * h) := by
  rw [pitchWeight, coeff, coeff]
  classical
  exact if_congr (by simp only [Matched, inv_one, one_mul]) (by rw [inv_one, one_mul]) rfl

theorem pitchWeight_zero (g : Gal(K/ℚ)) :
    v.pitchWeight 0 g = v.contact g := by
  simp only [pitchWeight, coeff, matched_zero, inv_one, one_mul, ite_true]
  split
  · exact (v.contact_eq g).symm
  · exact (v.contact_eq_zero ‹_›).symm

theorem pitchWeight_nonneg (j : ℤ) (g : Gal(K/ℚ)) : 0 ≤ v.pitchWeight j g :=
  coeff_nonneg ..

theorem pitchWeight_eq_zero (hg : ¬ v.IsFrobPow g j) :
    v.pitchWeight j g = 0 :=
  coeff_off <| by simpa only [Matched, isFrobPow_iff, zpow_neg, inv_one, one_mul] using hg

theorem pitchWeight_of_ne (hg : v.IsFrobPow g j) (hj : j ≠ 0) :
    v.pitchWeight j g =
      logPrime v.p * min 1 (Real.exp (j * logPrime v.p)) / v.ramIdx ℚ := by
  refine Matched.coeff_nonzero_shift ?_ hj
  simpa only [Matched, isFrobPow_iff, zpow_neg, inv_one, one_mul] using hg

theorem pitchWeight_pos :
    0 < v.pitchWeight j g ↔ v.IsFrobPow g j ∧ v.pitchPoint j g ≠ 1 := by
  rw [Ne, pitchPoint_eq_one]
  by_cases h : j = 0
  · rw [h, pitchWeight_zero, contact_pos, isFrobPow_zero, and_iff_right rfl]
  rw [and_iff_left (by exact fun hi => h hi.1)]
  refine ⟨fun hx => by_contradiction fun hg => hx.ne' (v.pitchWeight_eq_zero hg), fun hg => ?_⟩
  rw [pitchWeight_of_ne _ hg h]
  have := logPrime_pos v.p
  have := v.ramIdx_pos ℚ
  positivity

open scoped ENNReal

open Classical in
theorem primeLambda_apply (s) :
    v.primeLambda s = ∑' z : ℤ × Gal(K/ℚ),
      if v.pitchPoint z.1 z.2 ∈ s then ENNReal.ofReal (v.pitchWeight z.1 z.2) else 0 := by
  rw [primeLambda, Measure.sum_apply_of_countable, ENNReal.tsum_prod']
  refine tsum_congr fun j => ?_
  rw [Measure.finsetSum_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, indicator, smul_eq_mul]
  split <;> first | exact mul_one _ | exact mul_zero _

theorem primeLambda_singleton (j : ℤ) (g : Gal(K/ℚ)) :
    v.primeLambda {v.pitchPoint j g} = ENNReal.ofReal (v.pitchWeight j g) := by
  rw [primeLambda_apply, tsum_eq_single (j, g), ite_eq_left (by exact rfl)]
  exact fun ⟨_,_⟩ h => ite_eq_right
    (fun h' => h (by rw [Prod.mk.injEq]; exact v.pitchPoint_inj.mp h'))

theorem primeLambda_one : v.primeLambda {1} = 0 := by
  rw [← v.pitchPoint_one, primeLambda_singleton, pitchWeight_zero,
    contact_one, ENNReal.ofReal_zero]

theorem primeLambda_pos (s) :
    0 < v.primeLambda s ↔
      ∃ j g, v.pitchPoint j g ∈ s ∧ v.IsFrobPow g j ∧ v.pitchPoint j g ≠ 1 := by
  rw [pos_iff_ne_zero, Ne, primeLambda_apply, ENNReal.tsum_eq_zero, not_forall]
  simp only [Prod.exists, ite_eq_right_iff, Classical.not_imp, ENNReal.ofReal_eq_zero,
    not_le, pitchWeight_pos]

instance : IsFiniteMeasureOnCompacts v.primeLambda where
  lt_top_of_isCompact _ hs := by
    rw [primeLambda_apply, tsum_eq_sum (s := (v.finite_pitch hs).toFinset)]
    · refine ENNReal.sum_lt_top.mpr (fun z _ => ?_)
      split
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top
    · exact fun z h => ite_eq_right (fun hz => h (Finite.mem_toFinset _ |>.mpr hz))

theorem mem_support_primeLambda (x) :
    x ∈ v.primeLambda.support ↔
      (∃ j g, v.IsFrobPow g j ∧ x = v.pitchPoint j g) ∧ x ≠ 1 := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    let S : Set (ℤ × Gal(K/ℚ)) := {z | v.IsFrobPow z.2 z.1 ∧ v.pitchPoint z.1 z.2 ≠ 1}
    have hc := (v.pitchEmbedding.isClosedMap S (isClosed_discrete _)).isOpen_compl
    suffices x ∈ Function.uncurry v.pitchPoint '' S by
      obtain ⟨⟨j,g⟩,⟨hg,hne⟩,rfl⟩ := this
      exact ⟨⟨j,g,hg,rfl⟩, hne⟩
    by_contra hx
    obtain ⟨j,g,hp,hg,hne⟩ := (v.primeLambda_pos _).mp (h _ (hc.mem_nhds hx))
    exact hp ⟨(j,g), ⟨hg,hne⟩, rfl⟩
  · rintro ⟨⟨j,g,hg,rfl⟩,hne⟩ U hU
    exact (v.primeLambda_pos U).mpr ⟨j,g,mem_of_mem_nhds hU,hg,hne⟩

theorem finite_support_primeLambda {s} (hs : IsCompact s) :
    (s ∩ v.primeLambda.support).Finite :=
  ((v.finite_pitch hs).image (Function.uncurry v.pitchPoint)).subset fun x hx => by
    obtain ⟨⟨j,g,_,rfl⟩,_⟩ := (v.mem_support_primeLambda x).mp hx.2
    exact ⟨(j,g), hx.1, rfl⟩

/-- Negative pitches as inverses. -/
theorem pitchWeight_inv :
    v.pitchWeight (-j) g⁻¹ =
      Real.exp (-(j * logPrime v.p)) * v.pitchWeight j g := by
  by_cases hj : j = 0
  · rw [hj, neg_zero, pitchWeight_zero, pitchWeight_zero, contact_inv, Int.cast_zero,
      zero_mul, neg_zero, Real.exp_zero, one_mul]
  by_cases hg : v.IsFrobPow g j
  · rw [pitchWeight_of_ne _ hg.inv (neg_ne_zero.mpr hj), pitchWeight_of_ne _ hg hj,
      ← mul_div_assoc, mul_left_comm, Int.cast_neg, neg_mul]
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, min_comm]
  · rw [pitchWeight_eq_zero, pitchWeight_eq_zero _ hg, mul_zero]
    exact fun h => hg (by simpa only [inv_inv, neg_neg] using h.inv)

theorem lintegral_primeLambda (f : TimeGroup Gal(K/ℚ) → ℝ≥0∞) :
    (∫⁻ z, f z ∂v.primeLambda) = ∑' j, ∑ g,
      ENNReal.ofReal (v.pitchWeight j g) * f (v.pitchPoint j g) := by
  simp only [primeLambda, lintegral_sum_measure, lintegral_finsetSum_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem hasSum_integral_primeLambda {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : TimeGroup Gal(K/ℚ) → E} (hf : Integrable f v.primeLambda) :
    HasSum (fun j => ∑ g, v.pitchWeight j g • f (v.pitchPoint j g))
      (∫ z, f z ∂v.primeLambda) := by
  rw [primeLambda] at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun (fun j => ?_)
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (pitchWeight_nonneg ..)]
  · exact fun _ _ => (integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

end OAI.NumberTheory.Langlands.FinPlace
