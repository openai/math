module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Simultaneous thin boundaries from dyadic shifts

Given a finite measure on a box, slightly translate the dyadic grid so
the boundary strips have volume at most exponential-in-depth times the
strip width (all depths and strip widths simultaneously).
-/

noncomputable section

namespace OAI.Analysis.Langlands.Energy.Cubing

open Set MeasureTheory Filter Topology
open scoped ENNReal

private lemma thin_point (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 0 < r →
      μ (Metric.closedBall s r) ≤ ENNReal.ofReal (A * r) := by
  have : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot]
    simp
  obtain ⟨s, hs, ht, hb⟩ := (ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))).and (ae_restrict_of_ae
      ((Besicovitch.ae_tendsto_rnDeriv μ volume).and (μ.rnDeriv_lt_top volume))) |>.exists
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht (gt_mem_nhds hc))
  replace hδ : 0 < δ := hδ
  let A := max (max 1 (c.toReal * 2)) (μ.real univ / δ)
  have hA : 1 ≤ A := le_max_of_le_left (le_max_left ..)
  refine ⟨s, hs, A, hA, fun r hr => ?_⟩
  rcases lt_or_ge r δ with hlt | hge
  · have hh : μ (Metric.closedBall s r) / volume (Metric.closedBall s r) < c :=
      h (show r ∈ Ioo 0 δ from ⟨hr, hlt⟩)
    rw [Real.volume_closedBall] at hh
    apply ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hh.le).trans
    rw [← ENNReal.ofReal_toReal hc'.ne, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right ..)) hr.le)
  · apply (measure_mono (subset_univ _)).trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    apply ENNReal.ofReal_le_ofReal
    exact ((div_le_iff₀ hδ).mp (le_max_right _ _ : μ.real univ / δ ≤ A)).trans
      (mul_le_mul_of_nonneg_left hge (by linarith))

variable {ι : Type*}

@[expose] public def bin (s : ℝ) (n : ℕ) (v : ι → ℝ) (i : ι) : ℤ :=
  ⌊(v i + s) * 2 ^ n⌋

/-- The range to use for shifts and bounded points. -/
@[expose] public def keys (n : ℕ) : Finset ℤ :=
  .Icc (-(4 * 2 ^ n)) (4 * 2 ^ n)

public lemma keys_card (n : ℕ) : (keys n).card ≤ 9 * 2 ^ n := by
  rw [keys, Int.card_Icc]
  have : (2^n:ℤ) = ((2^n:ℕ):ℤ) := by norm_cast
  have : 1 ≤ (2^n:ℕ) := Nat.one_le_pow _ _ (by decide)
  omega

public lemma keys_bin {s : ℝ} (hs : s ∈ Icc 0 1) (n : ℕ) (v : ι → ℝ)
    (i : ι) (h : |v i| ≤ 2) :
    bin s n v i ∈ keys n ∧ bin s n v i + 1 ∈ keys n := by
  have hl : -(4*2^(n):ℤ) ≤ bin s n v i := by
    rw [bin, Int.le_floor]
    push_cast
    rw [← neg_mul]
    gcongr
    linarith [(abs_le.mp h).1, hs.1]
  have hu : bin s n v i < (4*2^n : ℤ) := by
    rw [bin, Int.floor_lt]
    push_cast
    gcongr
    linarith [(abs_le.mp h).2, hs.2]
  simp only [keys, Finset.mem_Icc]
  omega

variable [Fintype ι]

private lemma cross {s : ℝ} (hs : s ∈ Icc 0 1) {n : ℕ}
    {v w : ι → ℝ} (hv : ∀ i, |v i| ≤ 2) {r : ℝ} (hle : dist v w ≤ r)
    (hne : bin s n v ≠ bin s n w) :
    ∃ i, ∃ k ∈ keys n, (k : ℝ) / 2^n - v i ∈ Metric.closedBall s r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hd := dist_le_pi_dist v w i |>.trans hle
  rw [Real.dist_eq] at hd
  have l : v i + s < (↑(bin s n v i + 1 : ℤ) : ℝ) / 2 ^ n := by
    rw [lt_div_iff₀ (by positivity), ← Int.floor_lt]
    exact lt_add_one _
  have u : (bin s n v i : ℝ) / 2 ^ n ≤ v i + s :=
    (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  have hb := keys_bin hs n v i (hv i)
  refine ⟨i, ?_⟩
  simp only [Metric.mem_closedBall, Real.dist_eq, abs_le]
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨_, hb.2, ?_⟩
    have : (↑(bin s n v i + 1 : ℤ) : ℝ) / 2 ^ n ≤ w i + s :=
      (div_le_iff₀ (by positivity)).mpr (Int.le_floor.mp h)
    constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
  · refine ⟨_, hb.1, ?_⟩
    have : w i + s < (bin s n v i : ℝ) / 2 ^ n :=
      (lt_div_iff₀ (by positivity)).mpr (Int.floor_lt.mp h)
    constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]

/-- Choose one translation of all dyadic cuts. Aggregate all the
projected measures relative to each cut, with exponential weights,
then choose a translation of finite upper density. -/
public lemma shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ι → ℝ) (hf : Measurable f) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (r : ℝ), 0 < r →
      μ {x | (∀ i, |f x i| ≤ 2) ∧ ∃ w, dist (f x) w ≤ r ∧ bin s n (f x) ≠ bin s n w}
        ≤ ENNReal.ofReal (A * 4 ^ n * r) := by
  let F (n : ℕ) (i : ι) (k : ℤ) (x : α) := (k : ℝ) / 2 ^ n - f x i
  have mF n i k : Measurable (F n i k) := measurable_const.sub ((measurable_pi_apply i).comp hf)
  let ν n := ∑ i, ∑ k ∈ keys n, μ.map (F n i k)
  let ρ := Measure.sum fun n => ((4^n)⁻¹ : ℝ≥0∞) • ν n
  have : IsFiniteMeasure ρ := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    let B : ℝ≥0∞ := (Fintype.card ι) * (9 * μ univ)
    calc
      _ ≤ ∑' n : ℕ, B * (2/4)^n := by
        apply ENNReal.tsum_le_tsum
        intro n
        simp only [Measure.smul_apply, smul_eq_mul, ν, Measure.finsetSum_apply,
          Measure.map_apply (mF _ _ _) MeasurableSet.univ, preimage_univ,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        have hc : ((keys n).card : ℝ≥0∞) ≤ 9 * 2 ^ n := by exact_mod_cast keys_card n
        calc
          _ ≤ (4^n)⁻¹ * (Fintype.card ι * ((9*2^n) * μ univ)) := by gcongr
          _ = _ := by unfold B; rw [ENNReal.inv_pow, div_eq_mul_inv]; ring
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        apply ENNReal.mul_lt_top (by unfold B; finiteness)
        rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
        exact (ENNReal.div_lt_iff (by norm_num) (.inl (by finiteness))).mpr (by norm_num)
  obtain ⟨s, hs, A, hA, hb⟩ := thin_point ρ
  refine ⟨s, hs, A, hA, fun n r hr => ?_⟩
  have hm := measurableSet_closedBall (x := s) (ε := r)
  have he : ν n (Metric.closedBall s r) ≤ ENNReal.ofReal (A * 4 ^ n * r) := by
    rw [mul_comm A, mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ENNReal.inv_mul_le_iff (by positivity) (by finiteness)]
    apply le_trans _ (hb r hr)
    rw [Measure.sum_apply _ hm]
    exact ENNReal.le_tsum (f := fun i => (4 ^ i)⁻¹ * ν i (Metric.closedBall s r)) n
  apply le_trans _ he
  simp only [ν, Measure.finsetSum_apply, Measure.map_apply (mF _ _ _) hm]
  refine le_trans (measure_mono (t := ⋃ i, ⋃ k ∈ keys n,
    F n i k ⁻¹' Metric.closedBall s r) ?_) ?_
  · rintro x ⟨h, _, hd, ne⟩
    simpa only [mem_iUnion, exists_prop, mem_preimage, F] using cross hs h hd ne
  · apply (measure_iUnion_le ..).trans
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le ..

variable {s : ℝ} {m n : ℕ} {v w : ι → ℝ}

public lemma dist_bin (h : bin s n v = bin s n w) : dist v w ≤ (2 ^ n)⁻¹ := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, inv_eq_one_div, le_div_iff₀ (by positivity), ← abs_of_pos
    (show 0 < (2:ℝ)^n by positivity), ← abs_mul]
  have he := congrFun h i
  unfold bin at he
  have h₁ := Int.fract_nonneg ((v i+s)*2^n)
  have h₂ := Int.fract_lt_one ((v i+s)*2^n)
  rw [Int.fract, he] at h₁ h₂
  have h₃ := Int.fract_nonneg ((w i+s)*2^n)
  have h₄ := Int.fract_lt_one ((w i+s)*2^n)
  unfold Int.fract at h₃ h₄
  rw [abs_le]
  constructor <;> linarith

omit [Fintype ι] in
public lemma refine_bin (hm : m ≤ n) (h : bin s n v = bin s n w) :
    bin s m v = bin s m w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  ext i
  have h₂ (x) : bin s (m+k) x i / 2^k = bin s m x i := by
    simpa [bin, pow_add, ← mul_assoc] using Int.mul_cast_floor_div_cancel_of_pos
      (n := 2^k) (by positivity) ((x i+s)*2^m)
  rw [← h₂, ← h₂, h]

omit [Fintype ι] in
public lemma bin_sub (k : ι → ℤ) :
    bin s n (v - fun i ↦ (k i : ℝ)) = bin s n v - fun i ↦ k i * 2 ^ n := by
  ext i
  unfold bin
  simp only [Pi.sub_apply]
  rw [← Int.floor_sub_intCast]
  congr 1
  push_cast
  ring

end OAI.Analysis.Langlands.Energy.Cubing
