module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Stock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Purify a bounded function preserving moments against a small family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

private structure Valid (f : Ω → ℝ) : Prop where
  meas : Measurable f
  le (x : Ω) : |f x| ≤ 1

private def hole (f : Ω → ℝ) := {x | |f x| ≠ 1}

private lemma Valid.hole_meas {f : Ω → ℝ} (h : Valid f) :
    MeasurableSet (hole f) := (measurableSet_eq_fun h.meas.norm measurable_const).compl

private lemma jump {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| = 1) :
    |a + b * (1 - |a|)| ≤ 1 ∧
      (|a + b * (1 - |a|)| = 1 ∨ |a + (-b) * (1 - |a|)| = 1) := by
  have hz := abs_nonneg a
  have hc := abs_choice a
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hb with rfl | rfl <;>
    simp only [neg_mul, one_mul, neg_neg] <;>
    simp only [abs_eq (by norm_num : (0 : ℝ) ≤ 1), abs_le] at * <;> grind only

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J I : Type} {s : J → Ω → ℝ}

open Cardinal

private lemma Valid.int {f : Ω → ℝ} (h : Valid f) : Integrable f μ :=
  Integrable.of_bound h.meas.aestronglyMeasurable 1 (.of_forall h.le)

/-- Push the nonsaturated mass at least halfway to signs,
preserving existing signs and preserving the desired moments. -/
private lemma step (hs : Stock μ s) (unc : ℵ₀ < #J) (hi : #I < #J)
    (E : I → Set Ω) (he : ∀ i, MeasurableSet (E i)) (f : Ω → ℝ) (hf : Valid f) :
    ∃ g, Valid g ∧
      (∀ i, ∫ x in E i, g x ∂μ = ∫ x in E i, f x ∂μ) ∧
      (∀ x, |f x| = 1 → g x = f x) ∧
      μ.real (hole g) ≤ μ.real (hole f) / 2 := by
  let b x := 1 - |f x|
  have mb : Measurable b := measurable_const.sub hf.meas.norm
  have lb : MemLp b 2 μ := MemLp.of_bound mb.aestronglyMeasurable 1 <|
    .of_forall fun x => abs_le.mpr ⟨by dsimp [b]; linarith [hf.le x], sub_le_self _ (abs_nonneg _)⟩
  obtain ⟨j, hj⟩ := hs.fresh unc hi (fun i => (E i).indicator b)
    (fun i => lb.indicator (he i))
  have holeZero (i) : ∫ x in E i, s j x * b x ∂μ = 0 := by
    rw [← integral_indicator (he i), ← hj i]
    congr 1; ext x; by_cases hx : x ∈ E i <;> simp [hx]

  let g (t : ℝ) x := f x + t * s j x * b x
  have vg (t) (ht : |t| = 1) : Valid (g t) := by
    refine ⟨hf.meas.add ((measurable_const.mul (hs.meas j)).mul mb), fun x => ?_⟩
    exact (jump (hf.le x) (by rw [abs_mul, ht, hs.sign, one_mul])).1
  have fixg (t x) (hx : |f x| = 1) : g t x = f x := by simp [g, b, hx]
  have sub (t) : hole (g t) ⊆ hole f :=
    fun x hx heq => hx (by rw [fixg t x heq, heq])
  have dis : Disjoint (hole (g 1)) (hole (g (-1))) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases (jump (hf.le x) (hs.sign j x)).2 with h | h
    · exact hx (by simpa [g, b] using h)
    · exact hy (by simpa [g, b] using h)
  have halve : μ.real (hole (g 1)) + μ.real (hole (g (-1))) ≤ μ.real (hole f) := by
    rw [← measureReal_union dis (vg _ (by simp)).hole_meas]
    exact measureReal_mono (Set.union_subset (sub _) (sub _))
  obtain ⟨t, ht, hl⟩ : ∃ t, |t| = 1 ∧ μ.real (hole (g t)) ≤ μ.real (hole f) / 2 := by
    rcases le_total (μ.real (hole (g 1))) (μ.real (hole (g (-1)))) with h | h
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  refine ⟨g t, vg t ht, fun i => ?_, fixg t, hl⟩
  rw [← sub_eq_zero, ← integral_sub (vg t ht).int.integrableOn hf.int.integrableOn]
  simp [g, mul_assoc, integral_const_mul, holeZero]

/-- Exact rounding: preserve all prescribed moments while replacing
a [-1,1]-valued function by a sign. -/
lemma Stock.purify (hs : Stock μ s) (unc : ℵ₀ < #J) (hi : #I < #J)
    (E : I → Set Ω) (he : ∀ i, MeasurableSet (E i))
    (f : Ω → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) :
    ∃ g, Measurable g ∧ (∀ x, |g x| = 1) ∧
      ∀ i, ∫ x in E i, g x ∂μ = ∫ x in E i, f x ∂μ := by
  classical
  choose next v money fixed half using step hs unc hi E he
  let u : ℕ → {f : Ω → ℝ // Valid f} :=
    Nat.rec ⟨f, mf, hf⟩ fun _ b => ⟨_, v b.val b.property⟩
  let F n := (u n).val
  have m n : Measurable (F n) := (u n).property.meas
  have cost i n : ∫ x in E i, F n x ∂μ = ∫ x in E i, f x ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih => exact (money _ (u n).property i).trans ih
  have decay n : μ.real (hole (F n)) ≤ μ.real (hole f) * (1 / 2) ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ n ih =>
      refine (half _ (u n).property).trans ?_
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact div_le_div_of_nonneg_right ih (by norm_num)

  have ae : ∀ᵐ x ∂μ, ∃ n, |F n x| = 1 := by
    have h : Tendsto (fun n : ℕ => μ.real (hole f) * (1 / 2) ^ n) atTop (𝓝 0) := by
      rw [← mul_zero (μ.real (hole f))]
      exact tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto' h fun n => ?_) measureReal_nonneg
    exact le_trans (measureReal_mono (s₂ := hole (F n)) fun _ hx h => hx ⟨n, h⟩) (decay n)
  have persists x n l (hn : |F n x| = 1) (h : n ≤ l) : F l x = F n x := by
    induction l, h using Nat.le_induction with
    | base => rfl
    | succ l _ ih =>
      have hl : |F l x| = 1 := by rw [ih, hn]
      exact (fixed _ (u l).property x hl).trans ih
  let A := ⋃ n, {x | F n x = 1}
  let g : Ω → ℝ := fun x => if x ∈ A then 1 else -1
  have lim : ∀ᵐ x ∂μ, Tendsto (F · x) atTop (𝓝 (g x)) := by
    filter_upwards [ae] with x hx
    refine tendsto_const_nhds.congr' ?_
    by_cases ha : x ∈ A
    · obtain ⟨n, (hn : F n x = 1)⟩ := Set.mem_iUnion.mp ha
      filter_upwards [eventually_ge_atTop n] with l hl
      rw [persists x n l (by simp [hn]) hl]
      simp [g, ha, hn]
    · obtain ⟨n, hn⟩ := hx
      have ne : F n x ≠ 1 := fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩)
      have e := ((abs_eq zero_le_one).mp hn).resolve_left ne
      filter_upwards [eventually_ge_atTop n] with l hl
      rw [persists x n l hn hl]
      simp [g, ha, e]
  have ma : MeasurableSet A :=
    .iUnion fun n => measurableSet_eq_fun (m n) measurable_const
  refine ⟨g, .ite ma measurable_const measurable_const, fun x => ?_, fun i => ?_⟩
  · by_cases hx : x ∈ A <;> simp [g, hx]
  · have t := tendsto_integral_of_dominated_convergence (μ := μ.restrict (E i)) (fun _ => 1)
      (fun n => (m n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (u n).property.le)
      (ae_restrict_of_ae lim)
    simp only [cost] at t
    exact tendsto_nhds_unique t tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
