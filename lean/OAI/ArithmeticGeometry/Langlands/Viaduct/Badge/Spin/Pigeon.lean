module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Shift

/-!
# Quantitative pigeonhole for translates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

open Set

/-- Many events of uniformly positive probability force overlap. -/
lemma repeat_digit [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : ℕ → Set Pattern),
      (∀ i, MeasurableSet (E i)) → (∀ i, a ≤ μ.real (E i)) →
      ∃ i j, i ≠ j ∧ c ≤ μ.real (E i ∩ E j) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2/a)
  rw [div_lt_iff₀ ha] at hn
  let c := a / 2 / ((n:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro E me big
  by_contra! fail
  let U (m : ℕ) := ⋃ i ∈ Finset.range m, E i
  have loop (m : ℕ) (hm : m ≤ n) : (m:ℝ) * (a/2) ≤ μ.real (U m) := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
      have bump : μ.real (U m ∩ E m) ≤ a/2 := by
        unfold U
        simp only [iUnion_inter]
        refine (measureReal_biUnion_finset_le ..).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ c fun i hi =>
          (fail i m (Finset.mem_range.mp hi).ne).le).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
        have hh : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (by omega : m ≤ n+1)
        refine (mul_le_mul_of_nonneg_right hh hc.le).trans ?_
        exact (mul_div_cancel₀ _ (by positivity)).le
      have union := measureReal_union_add_inter (μ := μ) (s := U m) (me m)
        (measure_ne_top _ _)
      rw [show U (m+1) = U m ∪ E m from by
        unfold U
        rw [Finset.range_add_one]
        simp [union_comm], Nat.cast_add,
        Nat.cast_one]
      linarith [ih (by omega), big m]
  linarith [(loop n le_rfl).trans measureReal_le_one]

lemma collide (M : ArrayLaw r μ) (F : Finset ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Set Pattern), MeasurableSet E → a ≤ μ.real E →
      ∀ B : Finset ℕ, ∃ m ∉ B, ∃ n ∉ B, m ≠ n ∧
        c ≤ μ.real (E ∩ (turn F ({m} ∆ {n}) ⁻¹' E)) := by
  have := M.prob
  obtain ⟨c, hc, rep⟩ := repeat_digit (μ := μ) a ha
  refine ⟨c, hc, ?_⟩
  intro E me big B
  obtain ⟨b, hb⟩ := Finset.exists_nat_subset_range B
  have off (i : ℕ) : b + i ∉ B := fun h => by
    have := Finset.mem_range.mp (hb h)
    omega
  let T (i : ℕ) := turn F {b+i} ⁻¹' E
  have tm (i) : MeasurableSet (T i) := (turn_preserving F M _).measurable me
  obtain ⟨i, j, ij, h⟩ := rep T tm fun i => big.trans_eq
    ((turn_preserving F M _).measureReal_preimage me.nullMeasurableSet).symm
  -- turn both events by the j shift.
  refine ⟨_, off i, _, off j, by omega, ?_⟩
  have key := (turn_preserving F M {b+j}).measureReal_preimage
    ((tm i).inter (tm j)).nullMeasurableSet
  refine (h.trans_eq key.symm).trans_eq ?_
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, T, turn_square F {b+j} z, turn_twice, and_comm]

lemma bucket [IsProbabilityMeasure μ] {K : Type} [Fintype K] [Nonempty K]
    (E : Set Pattern) (f : Pattern → K) :
    ∃ k : K, μ.real E / Fintype.card K ≤ μ.real (E ∩ (f ⁻¹' {k})) := by
  have h : μ.real E ≤ ∑ k : K, μ.real (E ∩ (f ⁻¹' {k})) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_iUnion_fintype_le _)
    intro x hx
    exact mem_iUnion.mpr ⟨f x, hx, rfl⟩
  by_contra! fail
  refine lt_irrefl _ ((h.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun k _ => fail k)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
