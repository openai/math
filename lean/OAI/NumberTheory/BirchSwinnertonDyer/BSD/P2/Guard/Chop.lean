module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace BSD.P2.Guard

/-- Smooth weights for a finite open cover of a closed set, summing to 1 there.
Each weight's nonzero locus is contained in the corresponding open set. -/
theorem smooth_partition {S : Set ℝ} (hS : IsClosed S) {ι : Type*} [Fintype ι]
    (U : ι → Set ℝ) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ t ∈ S, ∃ i, t ∈ U i) :
    ∃ f : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i t, f i t ∈ Icc 0 1) ∧
      (∀ i t, f i t ≠ 0 → t ∈ U i) ∧
      ∀ t ∈ S, ∑ i, f i t = 1 := by
  choose g gs gd gr using fun i => (ho i).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨h, hs, hd, hr⟩ := hS.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have gn i t : 0 ≤ g i t := (gr i (mem_range_self t)).1
  have hn t : 0 ≤ h t := (hr (mem_range_self t)).1
  let D t := (∑ i, g i t) + h t
  have ge i t : g i t ≤ D t :=
    (Finset.single_le_sum (f := fun i => g i t) (fun i _ => gn i t)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (hn t))
  have pos t : 0 < D t := by
    by_cases ht : t ∈ S
    · obtain ⟨i,hi⟩ := hc t ht
      rw [← gs] at hi
      exact lt_of_lt_of_le ((gn i t).lt_of_ne' hi) (ge i t)
    · have ht' : t ∈ Function.support h := hs.symm ▸ (show t ∈ Sᶜ from ht)
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => gn i t)
        ((hn t).lt_of_ne' ht')
  have dd : ContDiff ℝ ∞ D :=
    (ContDiff.sum (fun i _ => gd i)).add hd
  refine ⟨fun i t => g i t / D t,
    fun i => (gd i).div dd (fun t => (pos t).ne'),
    fun i t => ⟨div_nonneg (gn i t) (pos t).le, (div_le_one (pos t)).mpr (ge i t)⟩, ?_, ?_⟩
  · intro i t hne
    rw [← gs]
    exact fun he => hne (by simp [he])
  · intro t ht
    have hz : h t = 0 := by
      by_contra hn
      have : t ∈ Function.support h := hn
      rw [hs] at this
      exact this ht
    rw [← Finset.sum_div, div_eq_one_iff_eq (pos t).ne']
    simp [D, hz]

variable {a b : ℝ}

/-- Auxiliary: use a regular mesh in a strictly increasing coordinate `g`.
Open cells with slight overlap admit a smooth partition in the original coordinate. -/
private lemma mesh {g : ℝ → ℝ} (gc : Continuous g) (gm : StrictMono g)
    (hab : a < b) (ga : g a = 0) {s L : ℝ} (hs : 0 < s) (hL : s < L) :
    ∃ (n : ℕ) (l r : Fin n → ℝ) (φ : Fin n → ℝ → ℝ),
      n * s ≤ g b + s ∧
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ g (r i) - g (l i) ≤ L) ∧
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i t, φ i t ∈ Icc 0 1) ∧
      (∀ i t, t ∈ Icc a b → φ i t ≠ 0 → t ∈ Icc (l i) (r i)) ∧
      ∀ t ∈ Icc a b, ∑ i, φ i t = 1 := by
  let n := ⌊g b / s⌋₊ + 1
  have gb : 0 < g b := ga ▸ gm hab
  have hn : ⌊g b / s⌋₊ * s ≤ g b := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  let u (i : Fin n) := i.val * s - (L-s)/2
  let U i := g ⁻¹' Ioo (u i) (u i + L)
  have hc : ∀ t ∈ Icc a b, ∃ i, t ∈ U i := by
    rintro t ⟨hat,htb⟩
    let k := ⌊g t / s⌋₊
    have ht : 0 ≤ g t := ga ▸ gm.monotone hat
    have hk1 : k * s ≤ g t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
    have hk2 : g t < (k+1 : ℝ) * s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
    have hkn : k < n := Nat.succ_le_succ (Nat.floor_mono
      (div_le_div_of_nonneg_right (gm.monotone htb) hs.le))
    exact ⟨⟨k,hkn⟩, by constructor <;> dsimp only [u] <;> linarith⟩
  have hi (i : Fin n) :
      ∃ x y, (a ≤ x ∧ x < y ∧ y ≤ b ∧ g y - g x ≤ L) ∧
        ∀ t ∈ Icc a b, t ∈ U i → t ∈ Icc x y := by
    have h₁ : max (g a) (u i) < min (g b) (u i + L) := by
      have : i.val * s ≤ g b := le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hs.le) hn
      have hi : 0 ≤ i.val * s := by positivity
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      dsimp only [u]; constructor <;> constructor <;> linarith
    obtain ⟨x,hx,gx⟩ := intermediate_value_Icc hab.le gc.continuousOn
      ⟨le_max_left _ _, h₁.le.trans (min_le_left ..)⟩
    obtain ⟨y,hy,gy⟩ := intermediate_value_Icc hab.le gc.continuousOn
      ⟨(le_max_left _ _).trans h₁.le, min_le_left ..⟩
    refine ⟨x,y, ⟨hx.1, gm.lt_iff_lt.mp (by rwa [gx,gy]), hy.2, ?_⟩, ?_⟩
    · rw [gx, gy]
      exact (sub_le_sub (min_le_right ..) (le_max_right ..)).trans (by linarith)
    · rintro t ⟨hat,htb⟩ ⟨hlt,hgt⟩
      constructor
      · rw [← gm.le_iff_le, gx]
        exact max_le (gm.monotone hat) hlt.le
      · rw [← gm.le_iff_le, gy]
        exact le_min (gm.monotone htb) hgt.le
  choose l r hI hU using hi
  obtain ⟨φ,hd,hr,hsupp,h1⟩ := smooth_partition isClosed_Icc U
    (fun _ => isOpen_Ioo.preimage gc) hc
  exact ⟨n, l, r, φ, by simpa [n, add_mul] using hn, hI, hd, hr,
    fun i t ht h => hU i t ht (hsupp i t h), h1⟩

private lemma coord_bound {d : ℝ → ℝ} (hc : Continuous d) (hp : ∀ t, 0 < d t)
    {q δ : ℝ} (hab : a ≤ b) (hq : 1 < q) (hδ : 0 < δ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
      (∫ t in l..r, (d t)⁻¹) ≤ η / q →
      r-l < δ ∧ ∀ t ∈ Icc l r, r-l ≤ η * d t := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.continuousOn
  obtain ⟨y,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  obtain ⟨ε,hε,hsmall⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hc.continuousOn)
    _ (mul_pos (sub_pos.mpr hq) (hp y))
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, η/q * d x < min δ ε :=
    ((tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.div_const q).mul_const (d x))) :
      Tendsto (fun η => η/q * d x) _ (𝓝 (0/q * d x))).eventually
        (gt_mem_nhds (by simpa using lt_min hδ hε))
  filter_upwards [self_mem_nhdsWithin, he] with η (hη : 0 < η) hx
  intro l r hal hlr hrb hi
  obtain ⟨z,hz,hzm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hc.continuousOn
  have hsub := Icc_subset_Icc hal hrb
  have len : r-l ≤ η/q * d z := by
    rw [← div_le_iff₀ (hp z), div_eq_mul_inv, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact le_trans (intervalIntegral.integral_mono_on hlr intervalIntegrable_const
      ((hc.inv₀ (fun t => (hp t).ne')).intervalIntegrable l r)
      (fun t ht => (inv_le_inv₀ (hp z) (hp t)).mpr (hzm ht))) hi
  have hlt := lt_min_iff.mp (lt_of_le_of_lt
    (len.trans (mul_le_mul_of_nonneg_left (hmax (hsub hz)) (by positivity))) hx)
  refine ⟨hlt.1, fun t ht => ?_⟩
  have hdist : dist z t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1,hz.2,ht.1,ht.2,hlt.2]
  have hlow := hsmall z (hsub hz) t (hsub ht) hdist
  rw [Real.dist_eq, abs_lt] at hlow
  have : d z ≤ q * d t := by
    linarith [mul_le_mul_of_nonneg_left (hmin (hsub ht)) (sub_nonneg.mpr hq.le)]
  exact len.trans <| by
    simpa [← mul_assoc, div_mul_cancel₀ η hq0.ne'] using
      mul_le_mul_of_nonneg_left this (show 0 ≤ η/q by positivity)

/-- Smooth chop at positive scale `d` on `[a,b]`. Given `q>1` and `δ>0`,
for all sufficiently small positive `η`, get finitely many nondegenerate
closed subintervals, length `< δ` and bounded by `η*d` on each subinterval,
with smooth partition of unity, of count at most `q/η * ∫ d⁻¹`. -/
theorem smooth_chop {d : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn d (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < d t) {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ (n : ℕ) (l r : Fin n → ℝ) (φ : Fin n → ℝ → ℝ),
        n * η ≤ q * (∫ t in a..b, (d t)⁻¹) ∧
        (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ r i - l i < δ ∧
          ∀ t ∈ Icc (l i) (r i), r i - l i ≤ η * d t) ∧
        (∀ i, ContDiff ℝ ∞ (φ i)) ∧
        (∀ i t, φ i t ∈ Icc 0 1) ∧
        (∀ i t, t ∈ Icc a b → φ i t ≠ 0 → t ∈ Icc (l i) (r i)) ∧
        ∀ t ∈ Icc a b, ∑ i, φ i t = 1 := by
  let f t := d (projIcc a b hab.le t)
  have fc : Continuous f := hc.domRestrict.comp continuous_projIcc
  have fp t : 0 < f t := hp _ (projIcc _ _ _ _).prop
  have fe : EqOn f d (Icc a b) := fun t h => by simp [f, projIcc_of_mem _ h]
  let g x := ∫ t in a..x, (f t)⁻¹
  have ci : Continuous (fun t => (f t)⁻¹) := fc.inv₀ fun t => (fp t).ne'
  have gc : Continuous g := intervalIntegral.continuous_primitive ci.intervalIntegrable _
  have ga : g a = 0 := by simp [g]
  have gs l r : g r - g l = ∫ t in l..r, (f t)⁻¹ := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (ci.intervalIntegrable _ _) (ci.intervalIntegrable _ _)).symm
  have gm : StrictMono g := by
    intro l r hlr
    rw [← sub_pos, gs]
    exact intervalIntegral.integral_pos hlr ci.continuousOn
      (fun t _ => (inv_pos.mpr (fp t)).le)
      ⟨l, left_mem_Icc.mpr hlr.le, inv_pos.mpr (fp _)⟩
  have gb : 0 < g b := ga ▸ gm hab
  obtain ⟨v,hv,hvq⟩ := exists_between hq
  obtain ⟨u,hu,huv⟩ := exists_between hv
  have hu0 := zero_lt_one.trans hu
  have hv0 := zero_lt_one.trans hv
  have hs : ∀ᶠ η : ℝ in 𝓝[>] 0, η < (q-v)*g b :=
    mem_nhdsWithin_of_mem_nhds <| gt_mem_nhds (mul_pos (sub_pos.mpr hvq) gb)
  filter_upwards [self_mem_nhdsWithin, hs, coord_bound fc fp hab.le hu hδ]
    with η (hη : 0 < η) hs' len
  obtain ⟨n,l,r,φ,hn,hl,rest⟩ :=
    mesh gc gm hab ga (div_pos hη hv0) (div_lt_div_of_pos_left hη hu0 huv)
  refine ⟨n,l,r,φ,?_,?_,rest⟩
  · have ge : g b = ∫ t in a..b, (d t)⁻¹ :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [fe (show t ∈ Icc a b by simpa [uIcc_of_le hab.le] using ht)])
    rw [← ge]
    have hh := mul_le_mul_of_nonneg_right hn hv0.le
    rw [add_mul, mul_assoc, div_mul_cancel₀ η hv0.ne'] at hh
    linarith only [hh, hs']
  · intro i
    obtain ⟨hal,hlr,hrb,h⟩ := hl i
    rw [gs] at h
    obtain ⟨h₁,h₂⟩ := len _ _ hal hlr.le hrb h
    refine ⟨hal,hlr,hrb,h₁,fun t ht => ?_⟩
    rw [← fe (Icc_subset_Icc hal hrb ht)]
    exact h₂ t ht

end BSD.P2.Guard

end OAI.NumberTheory.BirchSwinnertonDyer
