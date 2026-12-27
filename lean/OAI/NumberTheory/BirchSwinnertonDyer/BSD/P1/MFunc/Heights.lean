module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Poisson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Good heights

Count, choose heights, and bound the log derivative horizontally.
We package the pre-cancellation (Cleared Hecke factors) count as a
Poisson-weighted budget `Light m` where `m` counts with multiplicity.
This same budget pays directly for the far terms in the Hadamard expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Set Complex

def rt (y : ℝ) : ℂ := 2 + I*y

@[simp] theorem rt_re (y) : (rt y).re = 2 := by simp [rt]
@[simp] theorem rt_im (y) : (rt y).im = y := by simp [rt]
theorem far_rt (y) : Far (rt y) := .inl (rt_re y).ge

def lcost (y : ℝ) : ℝ := Real.log (2 + |y|)

theorem lcost_lb (y) : 1/2 ≤ lcost y := by
  calc
    _ = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg y))

theorem lcost_pos (y) : 0 < lcost y := lt_of_lt_of_le (by norm_num) (lcost_lb y)

structure Light (m : ℂ → ℕ) : Prop where
  strip {a} : m a ≠ 0 → a.re ∈ Icc 0 1
  budget : ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (s : Finset ℂ),
    (∑ a ∈ s, (m a : ℝ) * pk (rt y) a) ≤ C * lcost y

variable {m n : ℂ → ℕ} {f : MFunc} {a z : ℂ} {y : ℝ}

namespace Light

theorem zero : Light 0 where
  strip := by simp
  budget := ⟨1, one_pos, fun y s => by simpa using (lcost_pos y).le⟩

theorem add (hm : Light m) (hn : Light n) : Light (m + n) where
  strip {a} h := by
    by_cases ha : m a = 0
    · apply hn.strip; simpa [ha] using h
    · exact hm.strip ha
  budget := by
    obtain ⟨C, hC, hc⟩ := hm.budget
    obtain ⟨D, hD, hd⟩ := hn.budget
    refine ⟨C+D, by positivity, fun y s => ?_⟩
    simpa [add_mul, Finset.sum_add_distrib] using add_le_add (hc y s) (hd y s)

theorem nsmul (hm : Light m) (k : ℕ) : Light (k • m) := by
  induction k with
  | zero => rw [zero_smul]; exact zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hm

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℂ → ℕ} (h : ∀ i, Light (w i)) :
    Light (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Light

/-- Unsigned multiplicities. -/
def mass (f : MFunc) (a : ℂ) := (f.ord a).natAbs

theorem cast_mass (f : MFunc) (a : ℂ) : (f.mass a : ℝ) = |(f.ord a : ℝ)| := by
  simp [mass]

theorem mass_ne : f.mass a ≠ 0 ↔ f.ord a ≠ 0 := Int.natAbs_ne_zero

/-- Logarithmic bound on the right edge. -/
def BoundRight (f : MFunc) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y, ‖logDeriv f (rt y)‖ ≤ C * lcost y

theorem Had.light (hf : f.Had) (he : f.FE) (h : ∀ a, 0 ≤ f.ord a) (hr : f.BoundRight) :
    Light f.mass where
  strip ha := hf.support (mass_ne.mp ha)
  budget := by
    obtain ⟨C, hC, hc⟩ := hr
    refine ⟨C, hC, fun y s => ?_⟩
    have hp (a) : 0 ≤ (f.ord a : ℝ) := by exact_mod_cast h a
    simp_rw [cast_mass, fun a => abs_of_nonneg (hp a)]
    have hs := hf.hasSum_pk he (rt y)
    rw [reg_eq (hf.ord_zero (far_rt _))] at hs
    refine (sum_le_hasSum s (fun a _ => ?_) hs).trans ((re_le_norm _).trans (hc y))
    by_cases ha : f.ord a = 0
    · simp [ha]
    exact mul_nonneg (hp _) (pk_nonneg ((hf.support ha).2.trans (by norm_num)))

private theorem pk_lower (ha : a.re ∈ Icc 0 1) (hi : a.im ∈ Icc y (y+1)) :
    1 ≤ 5 * pk (rt y) a := by
  rw [pk, inv_re, ← mul_div_assoc,
    le_div_iff₀ (normSq_pos.mpr ((far_rt _).sub_ne ha)), normSq_apply]
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hi
  simp
  nlinarith

namespace Light

/-- Unit interval bound, with multiplicities. Stating for every finite subset
also asserts local finiteness (see the gap argument below). -/
theorem count (h : Light m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (s : Finset ℂ), (∀ a ∈ s, a.im ∈ Icc y (y+1)) →
      ∑ a ∈ s, (m a : ℝ) ≤ C * lcost y := by
  obtain ⟨C, hC, hc⟩ := h.budget
  refine ⟨5*C, by positivity, fun y s hs => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc y s) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases h0 : m a = 0
  · simp [h0]
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (pk_lower (h.strip h0) (hs _ ha))

open MeasureTheory in
private theorem gap {x D η : ℝ} (hη : 0 < η) (hs : η ≤ 1/4) (hD : D * η < 1/4)
    (h : ∀ s : Finset ℂ, (∀ a ∈ s, a.im ∈ Icc x (x+1)) → ∑ a ∈ s, (m a : ℝ) ≤ D) :
    ∃ y ∈ Icc x (x+1), ∀ a, m a ≠ 0 → η ≤ |y - a.im| := by
  let S := {a : ℂ | m a ≠ 0 ∧ a.im ∈ Icc x (x+1)}
  have hc (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ S) : (s.card : ℝ) ≤ D := by
    calc
      _ = ∑ _ ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ s, (m a : ℝ) := Finset.sum_le_sum fun a ha => by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs ha).1
      _ ≤ _ := h s fun a ha => (hs ha).2
  have hf : S.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt D
    obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf n
    exact hn.not_ge (he ▸ hc s hs)
  have hb := hc hf.toFinset hf.coe_toFinset.subset
  by_contra! h
  have hsub : Icc (x+1/4) (x+3/4) ⊆ ⋃ a ∈ hf.toFinset, Ioo (a.im-η) (a.im+η) := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨a, ha, hlt⟩ := h y ⟨by linarith, by linarith⟩
    obtain ⟨_, _⟩ := abs_lt.mp hlt
    exact mem_iUnion₂.mpr ⟨a, hf.mem_toFinset.mpr ⟨ha, by linarith, by linarith⟩,
      by linarith, by linarith⟩
  have hv := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le _ _)
  simp_rw [Real.volume_Icc, Real.volume_Ioo,
    show ∀ t, t + η - (t - η) = 2*η by intro; ring] at hv
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), Finset.sum_const,
    nsmul_eq_mul, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
  linarith [mul_le_mul_of_nonneg_right hb hη.le]

end Light

/-- `y` has a gap of `c / log (2 + |y|)` from the ordinates. -/
def Gap (m : ℂ → ℕ) (c y : ℝ) : Prop :=
  ∀ a, m a ≠ 0 → c / lcost y ≤ min 1 |y - a.im|

private theorem lcost_cmp {x : ℝ} (hy : y ∈ Icc x (x+1)) : lcost x ≤ 2 * lcost y := by
  have hb : |x| ≤ |y| + 1 := abs_le.mpr
    ⟨by linarith [hy.2, neg_le_abs y], by linarith [hy.1, le_abs_self y]⟩
  unfold lcost
  rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])

theorem Light.heights (h : Light m) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∃ y ∈ Icc x (x+1), Gap m c y := by
  obtain ⟨C, hC, hc⟩ := h.count
  let b := min (1/8) (1/8 / C)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b/2, by positivity, fun x => ?_⟩
  have hη : b / lcost x ≤ 1/4 := by
    rw [div_le_iff₀ (lcost_pos _)]
    exact (min_le_left _ _).trans (by linarith [lcost_lb x])
  have hD : C * lcost x * (b / lcost x) < 1/4 := by
    rw [mul_assoc, mul_div_cancel₀ _ (lcost_pos _).ne', mul_comm]
    exact lt_of_le_of_lt ((le_div_iff₀ hC).mp (min_le_right ..)) (by norm_num)
  obtain ⟨y, hy, hg⟩ := gap (div_pos hb (lcost_pos _)) hη hD (hc x)
  refine ⟨y, hy, fun a ha => le_trans ?_ (le_min (hη.trans (by norm_num)) (hg a ha))⟩
  rw [div_div]
  exact div_le_div_of_nonneg_left hb.le (lcost_pos _) (lcost_cmp hy)

private theorem dk_horizontal (hz : z.re ∈ Icc (-1) 2) (hy : z.im = y)
    (ha : a.re ∈ Icc 0 1) :
    min 1 ‖z - a‖ * ‖dk z (rt y) a‖ ≤ 12 * pk (rt y) a := by
  let w := rt y
  have hw : 1 ≤ (w-a).re := by simp [w]; linarith [ha.2]
  have hn : w - a ≠ 0 := (far_rt _).sub_ne ha
  have hp := norm_pos_iff.mpr hn
  rw [pk, inv_re, normSq_eq_norm_sq]
  obtain he | he := eq_or_ne (z - a) 0
  · rw [he, norm_zero, min_eq_right (by norm_num), zero_mul]
    have : 0 ≤ (rt y - a).re := zero_le_one.trans hw
    positivity
  have hd : ‖w - z‖ ≤ 3 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp [w, hy, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    linarith [hz.1]
  have hb : min 1 ‖z-a‖ * ‖w-a‖ ≤ 4 * ‖z-a‖ := calc
    _ ≤ min 1 ‖z-a‖ * (3 + ‖z-a‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub w z a).trans
        (add_le_add_left hd _)) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      linarith [min_le_right 1 ‖z-a‖,
        mul_le_mul_of_nonneg_right (min_le_left 1 ‖z-a‖) (norm_nonneg (z-a))]
  rw [dk, inv_sub_inv he hn, sub_sub_sub_cancel_right, norm_div, norm_mul]
  change _ * (‖w-z‖ / (‖z-a‖ * ‖w-a‖)) ≤ 12 * ((w-a).re / ‖w-a‖^2)
  have := norm_pos_iff.mpr he
  field_simp
  rw [mul_right_comm]
  refine (mul_le_mul hb hd (by positivity) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hw this.le]

/-- Far terms with the full bound; near terms with one power of the distance.
This is before any cancellation. -/
theorem Light.dk_sum (hm : Light m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (z : ℂ), z.re ∈ Icc (-1) 2 → z.im = y →
      ∀ s : Finset ℂ,
        (∑ a ∈ s, (m a : ℝ) * (min 1 ‖z - a‖ * ‖dk z (rt y) a‖)) ≤ C * lcost y := by
  obtain ⟨C, hC, hc⟩ := hm.budget
  refine ⟨12*C, by positivity, fun y z hz hy s => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc y s) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm 12]
  by_cases ha : m a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (dk_horizontal hz hy (hm.strip ha)) (by positivity)

variable {c : ℝ}

theorem Gap.ord_zero (hg : Gap m c y) (hc : 0 < c) (hm : f.mass ≤ m) (hz : z.im = y) :
    f.ord z = 0 := by
  by_contra h
  have hp : 0 < m z := (Nat.pos_of_ne_zero (mass_ne.mpr h)).trans_le (hm z)
  have := (div_pos hc (lcost_pos _)).trans_le ((hg z hp.ne').trans (min_le_right _ _))
  simp [hz] at this

/-- Horizontal bound on every height with the gap. -/
theorem Had.horizontal (hf : f.Had) (hr : f.BoundRight)
    (hl : Light m) (hm : f.mass ≤ m) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, Gap m c y → ∀ z : ℂ, z.re ∈ Icc (-1) 2 → z.im = y →
      ‖logDeriv f z‖ ≤ B * lcost y ^ 2 := by
  obtain ⟨D, hD, hd⟩ := hr
  obtain ⟨C, hC, hb⟩ := hl.dk_sum
  refine ⟨C/c + 2*D, by positivity, fun y hg z hz hy => ?_⟩
  have hp := lcost_pos y
  rw [add_mul]
  refine (norm_le_norm_sub_add _ (logDeriv f (rt y))).trans (add_le_add ?_ ?_)
  · have hs := hf.expansion z (rt y)
    rw [reg_eq (hg.ord_zero hc hm hy), reg_eq (hf.ord_zero (far_rt _))] at hs
    rw [show C/c * lcost y^2 = C * lcost y / (c / lcost y) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    refine le_of_tendsto (hs.norm.mul_const _) (Filter.Eventually.of_forall fun s => ?_)
    refine ((mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans
      (le_trans ?_ (hb y z hz hy s)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, norm_intCast, ← cast_mass, mul_assoc, mul_comm _ (c / _)]
    by_cases ha : m a = 0
    · have : f.mass a = 0 := Nat.eq_zero_of_le_zero ((hm a).trans_eq ha)
      simp [ha, this]
    have hi : |y - a.im| ≤ ‖z - a‖ := by simpa [hy] using abs_im_le_norm (z-a)
    have hi' : c / lcost y ≤ min 1 ‖z - a‖ := (hg a ha).trans (min_le_min le_rfl hi)
    gcongr
    exact hm a
  · refine (hd y).trans ?_
    linarith [mul_le_mul_of_nonneg_left (lcost_lb y) (mul_nonneg hD.le hp.le)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
