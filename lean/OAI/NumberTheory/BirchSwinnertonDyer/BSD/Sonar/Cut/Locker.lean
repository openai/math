module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Wallet

/-!
# Spectral mass budgeting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

/-- Slab for shell counting (slightly flexible). It accommodates
both radial shells and shells by absolute imaginary part. -/
def Slab (n : ℕ) (z : ℂ) : Prop :=
  |z.im| ≤ exp (n+2) ∧ exp n ≤ 1 + ‖z‖

def weight (m : ℂ → ℝ) (a : ℝ) (z : ℂ) : ℝ :=
  ‖(m z : ℂ) / z‖ * exp (a * z.re)

def price (d : ℝ) (n : ℕ) : ℝ := (n+1 : ℝ)^d * exp (-n)

variable {m : ℂ → ℝ} {d a w : ℝ} {n : ℕ} {z : ℂ}

lemma price_nonneg (d : ℝ) (n : ℕ) : 0 ≤ price d n := by unfold price; positivity

lemma weight_nonneg : 0 ≤ weight m a z := by unfold weight; positivity
lemma weight_zero (hz : m z = 0) : weight m a z = 0 := by simp [weight, hz]

lemma slab_shell (z : ℂ) : Slab (shell z) z := by
  constructor
  · exact (Complex.abs_im_le_norm z).trans
      ((norm_lt_exp_shell z).le.trans (by gcongr; linarith))
  · rcases Nat.eq_zero_or_pos (shell z) with hz | hz
    · simp [hz]
    have hl := Nat.floor_pos.mp hz
    have hne : z ≠ 0 := by rintro rfl; simp [shell] at hz
    have := (le_log_iff_exp_le (norm_pos_iff.mpr hne)).mp
      (Nat.floor_le (by linarith : 0 ≤ log ‖z‖))
    exact this.trans (by linarith)

lemma group_bound {ι κ : Type} {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {w : κ → ℝ}
    {g : ι → κ} (hg : ∀ i ∈ s, g i ∈ t)
    (h : ∀ j ∈ t, ∀ r : Finset ι, (∀ i ∈ r, i ∈ s ∧ g i = j) → ∑ i ∈ r, f i ≤ w j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, w j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  exact Finset.sum_le_sum (fun j hj => h j hj _ (fun _ => Finset.mem_filter.mp))

lemma group_tsum {ι κ : Type} {s : Finset ι} {f : ι → ℝ} {w : κ → ℝ} {C : ℝ}
    (g : ι → κ) (hw : Summable w) (hw0 : ∀ j, 0 ≤ w j) (hC : 0 ≤ C)
    (h : ∀ j, ∀ r : Finset ι, (∀ i ∈ r, i ∈ s ∧ g i = j) → ∑ i ∈ r, f i ≤ C * w j) :
    ∑ i ∈ s, f i ≤ C * ∑' j, w j := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hw.sum_le_tsum (s.image g) (fun j _ => hw0 j)) hC)
  rw [Finset.mul_sum]
  exact group_bound (g := g) (fun _ => Finset.mem_image_of_mem _) (fun j _ => h j)

lemma sum_split {ι : Type} {s : Finset ι} {f : ι → ℝ} {C : ℝ}
    (P : ι → Prop) (h : ∀ r : Finset ι, r ⊆ s →
      ((∀ i ∈ r, P i) ∨ (∀ i ∈ r, ¬ P i)) → ∑ i ∈ r, f i ≤ C) :
    ∑ i ∈ s, f i ≤ 2 * C := by
  classical
  rw [← s.sum_filter_add_sum_filter_not P, two_mul]
  exact add_le_add
    (h _ (Finset.filter_subset ..) (Or.inl fun _ hi => (Finset.mem_filter.mp hi).2))
    (h _ (Finset.filter_subset ..) (Or.inr fun _ hi => (Finset.mem_filter.mp hi).2))

namespace Shoal
variable (h : Shoal m d)
include h

/-- Gap from zero and denominator savings on shells. -/
lemma denom : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), Slab n z → m z ≠ 0 →
    ‖z‖⁻¹ ≤ C * exp (-n) := by
  obtain ⟨B,hB⟩ := ((h.finite _ (isCompact_closedBall (0:ℂ) 1)).image (fun z => ‖z‖⁻¹)).bddAbove
  refine ⟨|B|+2, by positivity, fun n z hz hm => ?_⟩
  have hb : ‖z‖⁻¹ ≤ |B|+1 := by
    rcases le_total ‖z‖ 1 with k | k
    · exact (hB ⟨z,⟨by simpa, hm⟩,rfl⟩).trans (by linarith [le_abs_self B])
    · exact (inv_le_one_of_one_le₀ k).trans (by linarith [abs_nonneg B])
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hz.2 (by positivity)).trans ?_
  by_cases e : z = 0
  · subst z; simp; positivity
  rw [mul_add, inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  linarith

lemma norm_slice_le (y : ℝ) (hz : a ≤ y ∨ z.re = 0) :
    ‖slice m z y‖ ≤ weight m a z := by
  by_cases hm : m z = 0
  · rw [slice_zero hm, norm_zero]; exact weight_nonneg
  rw [slice, norm_mul, Complex.norm_exp, weight, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_comm _ y]
  gcongr 2
  rcases hz with le | e
  · exact mul_le_mul_of_nonpos_right le (h.left z hm)
  · simp [e]

/-- Mass in one bin. Sum in depth using damping. -/
lemma bin (b : Bay m d w) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, Slab n z) → (∀ z ∈ s, ∀ v ∈ s, |z.im - v.im| ≤ (n+1:ℝ)^w) →
    ∑ z ∈ s, weight m a z ≤ C * price d n := by
  obtain ⟨C,hC,bay⟩ := b
  obtain ⟨D,hD,den⟩ := h.denom
  refine ⟨C*D * (∑' j : ℕ, (j+1:ℝ)^d * exp (-a*j)), by positivity, ?_⟩
  intro n s hs width
  rw [mul_right_comm]
  have := price_nonneg d n
  refine group_tsum (fun z => ⌊|z.re|⌋₊) (summable_poly d ha)
    (fun _ => by positivity) (by positivity) ?_
  intro j r hr
  have k := bay (n+1) (by linarith) j r (by
    intro z hz
    refine ⟨?_, (hs z (hr z hz).1).1.trans (by gcongr; linarith)⟩
    rw [← (hr z hz).2]
    exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩)
    (fun z hz v hv => width z (hr z hz).1 v (hr v hv).1)
  calc
    _ ≤ (∑ z ∈ r, |m z|) * (D * exp (-n)) * exp (-a*j) := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro z hz
      by_cases hm : m z = 0
      · rw [weight_zero hm]; positivity
      have d : (j:ℝ) ≤ |z.re| := (hr z hz).2 ▸ Nat.floor_le (abs_nonneg _)
      rw [abs_of_nonpos (h.left z hm)] at d
      rw [weight, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (den n z (hs z (hr z hz).1) hm) (abs_nonneg _))
        (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
    _ ≤ (C * (((n:ℝ)+1)*(j+1))^d) * (D * exp (-n)) * exp (-a*j) := by
      gcongr
      refine k.trans ?_
      have := h.nonneg
      gcongr; nlinarith
    _ = _ := by rw [mul_rpow (by positivity) (by positivity), price]; ring

/-- Number of bins in slab is ≪ exp(n)/(n+1)^w. -/
lemma count (b : Bay m d w) (hw : w ≤ 1) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, Slab n z) → ∑ z ∈ s, weight m a z ≤ C * (n+1:ℝ)^(d-w) := by
  obtain ⟨C,hC,e⟩ := h.bin b ha
  refine ⟨(2*exp 2+1)*C, by positivity, ?_⟩
  intro n s hs
  let W := (n+1:ℝ)^w
  let x (z : ℂ) := (z.im + exp (n+2)) / W
  let H := 2 * exp (n+2) / W
  have hn : 0 < W := by positivity
  have hx z (hz : z ∈ s) : x z ∈ Set.Icc 0 H := by
    obtain ⟨l,u⟩ := abs_le.mp (hs z hz).1
    exact ⟨div_nonneg (by linarith) hn.le, div_le_div_of_nonneg_right (by linarith) hn.le⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range (⌊H⌋₊+1), C * price d n := by
      refine group_bound (g := fun z => ⌊x z⌋₊)
        (fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hx z hz).2))) ?_
      intro j _ r hr
      have lo z hz := (le_div_iff₀ hn).mp ((hr z hz).2 ▸ Nat.floor_le (hx z (hr z hz).1).1 :
        (j:ℝ) ≤ x z)
      have hi z hz := (div_lt_iff₀ hn).mp ((hr z hz).2 ▸ Nat.lt_floor_add_one _ : x z < j+1)
      refine e n r (fun z hz => hs z (hr z hz).1) (fun z hz w hw => ?_)
      rw [abs_le]
      constructor <;> linarith [lo z hz, hi z hz, lo w hw, hi w hw]
    _ ≤ (H + exp n/W) * (C * price d n) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have := price_nonneg d n
      gcongr
      · exact Nat.floor_le (by positivity)
      · exact (one_le_div hn).mpr ((rpow_le_self_of_one_le (by linarith) hw).trans (add_one_le_exp _))
    _ = _ := by
      rw [price, exp_neg]
      unfold H
      rw [exp_add]
      unfold W
      rw [rpow_sub (by positivity)]
      field_simp

lemma slab (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, Slab n z) → ∑ z ∈ s, weight m a z ≤ C * (n+1:ℝ)^d := by
  simpa using h.count h.bay zero_le_one ha

lemma slab_total (k : Taut m d) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, Slab n z) → ∑ z ∈ s, weight m a z ≤ C * (n+1) := by
  simpa using h.count k.bay (by linarith [k.hi]) ha

/-- For integrating primitives of the series. -/
lemma total_extra (ha : 0 < a) :
    ∃ C : ℝ, ∀ s : Finset ℂ, ∑ z ∈ s, weight m a z * ‖z‖⁻¹ ≤ C := by
  obtain ⟨C,hC,e⟩ := h.slab ha
  obtain ⟨D,hD,den⟩ := h.denom
  refine ⟨_, fun s => group_tsum shell (summable_poly d zero_lt_one)
    (fun _ => by positivity) (show 0 ≤ C*D by positivity) ?_⟩
  intro n r hr
  have g z hz : Slab n z := (hr z hz).2 ▸ slab_shell z
  rw [show C*D*_ = C*(n+1:ℝ)^d*(D*exp (-n)) by simp; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (e n r g) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  by_cases hm : m z = 0
  · simp [weight_zero hm]
  exact mul_le_mul_of_nonneg_left (den n z (g z hz) hm) weight_nonneg

end Shoal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
