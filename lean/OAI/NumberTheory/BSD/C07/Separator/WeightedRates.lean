module

public import OAI.NumberTheory.BSD.C07.Separator.Coarea
public import OAI.NumberTheory.BSD.C07.Separator.Level

/-!
A bound on threshold costs for limits of weighted averages of indicators.
The weights may be random: it suffices to have a bound on their own level costs.
-/

namespace OAI.NumberTheory.BSD.Separator

open MeasureTheory Filter Set Topology
open scoped ENNReal symmDiff

variable {Ω κ : Type*}

noncomputable section

@[expose] public def freq (A : ℕ → Set Ω) (n : ℕ) (x : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (A i).indicator 1 x

private theorem freq_bound {n : ℕ} (hn : 0 < n) (A : ℕ → Set Ω) (x : Ω) :
    freq A n x ∈ Icc (0 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
      by_cases h : x ∈ A i <;> simp [h])
  · rw [freq, inv_mul_le_iff₀ hn']
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
      show (A i).indicator 1 x ≤ (1 : ℝ) by by_cases h : x ∈ A i <;> simp [h])

private def layer (b : Ω → ℝ) (n k : ℕ) : Set Ω := {x | (k+1 : ℝ)/n ≤ b x}

private theorem freq_layer {n : ℕ} (hn : 0 < n) {b : Ω → ℝ} {x : Ω}
    (hb : b x ∈ Icc (0 : ℝ) 1) :
    dist (freq (layer b n) n x) (b x) < (n : ℝ)⁻¹ := by
  let m := ⌊b x * n⌋₊
  have hn' : 0 < (n : ℝ) := by positivity
  have hp := mul_nonneg hb.1 hn'.le
  have hm : (m : ℝ) ≤ b x * n := Nat.floor_le hp
  have hm' : b x * n < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    exact_mod_cast hm.trans ((mul_le_mul_of_nonneg_right hb.2 hn'.le).trans (one_mul _).le)
  have e (k : ℕ) : x ∈ layer b n k ↔ k < m := by
    change (k+1 : ℝ) / n ≤ b x ↔ k+1 ≤ ⌊b x * n⌋₊
    rw [div_le_iff₀ hn', Nat.le_floor_iff hp]
    push_cast
    rfl
  have e' : freq (layer b n) n x = (n : ℝ)⁻¹ * m := by
    rw [freq, ← Finset.sum_subset (Finset.range_mono hmn)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_]
      · simp
      · intro k hk
        rw [indicator_of_mem ((e k).2 (Finset.mem_range.1 hk))]
        rfl
    · intro k _ hk
      rw [indicator_of_notMem]
      simpa only [e] using mt Finset.mem_range.2 hk
  rw [e', Real.dist_eq, abs_lt]
  constructor <;> field_simp <;> linarith

variable [Fintype κ]

private def X (A : κ → ℕ → Set Ω) (b : κ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ j, freq (layer (b j) n) n x * freq (A j) n x

variable {A : κ → ℕ → Set Ω} {b : κ → Ω → ℝ}

private theorem bill_X {c : Set Ω → ℝ≥0∞} (hz : c ∅ = 0)
    (hs : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    {B : ℝ≥0∞} (hb : ∀ j t, c {x | t ≤ b j x} ≤ B)
    (A : κ → ℕ → Set Ω) {n : ℕ} (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) :
    Bill (volume.restrict (Ioo l r)) (fun t => c {x | t < X A b n x})
      (Fintype.card κ * B + (n : ℝ≥0∞)⁻¹ * ∑ j, ∑ i ∈ Finset.range n, c (A j i)) := by
  let s := (Finset.univ (α := κ)) ×ˢ (Finset.range n ×ˢ Finset.range n)
  let E : κ × ℕ × ℕ → Set Ω :=
    fun (j,i,k) => layer (b j) n k ∩ A j i
  let d := (n : ℝ)⁻¹ * (n : ℝ)⁻¹
  have e x : X A b n x = (∑ z ∈ s, (E z).indicator 1 x) * d := by
    have h (S T : Set Ω) : (T ∩ S).indicator 1 x = S.indicator 1 x * (T.indicator 1 x : ℝ) := by
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht, indicator]
    simp only [X, s, Finset.sum_product, E, h, ← Finset.sum_mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold freq; dsimp [d]; ring
  simp_rw [e]
  refine (coarea_bill hz hs s E hl (show 0 < d by unfold d; positivity)).relax ?_
  have h (j : κ) (i k : ℕ) : c (E (j,i,k)) ≤ B + c (A j i) :=
    le_add_self.trans ((hs (layer (b j) n k) _).trans (add_le_add (hb _ _) le_rfl))
  simp only [s, Finset.sum_product]
  grw [h]
  have hn' : (n : ℝ≥0∞)⁻¹ * n = 1 := ENNReal.inv_mul_cancel (by positivity) (by simp)
  have ed : ENNReal.ofReal d = (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
    unfold d
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  simp only [ed, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, mul_add]
  have cancel (x : ℝ≥0∞) : (n : ℝ≥0∞)⁻¹ * (n * x) = x := by rw [← mul_assoc, hn', one_mul]
  rw [mul_left_comm _ (Fintype.card κ : ℝ≥0∞)]
  simp only [mul_assoc, cancel, le_refl]

private theorem product_dist {x y x' y' δ : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx : dist x x' ≤ δ) (hy' : dist y y' ≤ δ) :
    dist (x*y) (x'*y') ≤ δ+δ := by
  refine (dist_triangle _ (x'*y) _).trans (add_le_add ?_ ?_)
  · rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hx
  · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hx'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx'.2).trans hy'

variable [MeasurableSpace Ω] {μ : Measure Ω} {g : κ → Ω → ℝ}

private theorem tendsto_X (hb : ∀ j x, b j x ∈ Icc (0 : ℝ) 1)
    (h : ∀ j, TendstoInMeasure μ (freq (A j)) atTop (g j)) :
    TendstoInMeasure μ (X A b) atTop (fun x => ∑ j, b j x * g j x) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let δ : ℝ := ε / (2 * Fintype.card κ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : (∑ _j : κ, (δ+δ)) < ε := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold δ
    field_simp
    linarith
  have hlim := tendsto_finsetSum Finset.univ (fun j _ => tendstoInMeasure_iff_dist.mp (h j) δ hδ)
  rw [Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ δ :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.eventually (ge_mem_nhds hδ)
  filter_upwards [eventually_gt_atTop 0, hev] with n hn hn'
  refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
  intro x hx
  by_contra! hb'
  apply hsmall.not_ge
  refine le_trans hx ((dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  apply product_dist (hb j x) (freq_bound hn _ _) ((freq_layer hn (hb j x)).le.trans hn')
  exact le_of_not_ge fun h => hb' (mem_iUnion₂.mpr ⟨j,hj,h⟩)

/-- Level selection for a weighted sum of empirical-rate limits. -/
public theorem weighted_level [IsFiniteMeasure μ]
    {c : Set Ω → ℝ≥0∞} (hz : c ∅ = 0)
    (hs : ∀ s t, c (s ∪ t) + c (s ∩ t) ≤ c s + c t)
    (hb : ∀ j x, b j x ∈ Icc (0 : ℝ) 1)
    (h : ∀ j, TendstoInMeasure μ (freq (A j)) atTop (g j))
    (hm : AEMeasurable (fun x => ∑ j, b j x * g j x) μ)
    {B C D : ℝ≥0∞} (hb' : ∀ j t, c {x | t ≤ b j x} ≤ B)
    (hc : ∃ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ * ∑ j, ∑ i ∈ Finset.range n, c (A j i) ≤ C)
    {l r : ℝ} (hl : 0 ≤ l)
    (hd : Fintype.card κ * B + C < D * ENNReal.ofReal (r-l)) :
    ∃ t ∈ Ioo l r, ∃ s : ℕ → Set Ω, (∀ n, c (s n) < D) ∧
      Tendsto (fun n => μ (s n ∆ {x | t < ∑ j, b j x * g j x})) atTop (𝓝 0) := by
  refine limit_level hm (tendsto_X hb h) ?_ hd
  refine (hc.and_eventually (eventually_gt_atTop 0)).mono ?_
  exact fun n hn => (bill_X hz hs hb' _ hn.2 hl).relax (add_le_add le_rfl hn.1)

end

end OAI.NumberTheory.BSD.Separator
