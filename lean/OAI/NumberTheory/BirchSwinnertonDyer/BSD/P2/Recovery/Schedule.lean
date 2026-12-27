module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.NumberTheory.Real.Irrational


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery

open Filter Finset
open scoped Topology BigOperators ComplexConjugate

def schedule (n : ℕ) : ℝ := 2 * Real.pi * (n + √2 * n^2)

open Complex

private lemma cesaro_shift {f : ℕ → ℂ} {B : ℝ} (hb : ∀ n, ‖f n‖ ≤ B) (h : ℕ) :
    Tendsto (fun N => (𝔼 n ∈ range N, f (n+h)) - 𝔼 n ∈ range N, f n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun (N : ℕ) => (h * B + h * B) / N) (fun N ↦ ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_range, ← sub_div,
    norm_div, norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have heq : (∑ n ∈ range N, f (n+h)) - ∑ n ∈ range N, f n =
      (∑ n ∈ range h, f (N+n)) - ∑ n ∈ range h, f n := by
    simp_rw [add_comm _ h]
    have t := sum_range_add f h N
    rw [add_comm h N] at t
    linear_combination sum_range_add f N h - t
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    apply (norm_sum_le_of_le _ (fun n _ ↦ hb _)).trans_eq <;> simp

private lemma mean_tendsto {ι : Type} {s : Finset ι} {f : ι → ℕ → ℂ} {z : ι → ℂ}
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (z i))) :
    Tendsto (fun n => 𝔼 i ∈ s, f i n) atTop (𝓝 (𝔼 i ∈ s, z i)) := by
  simp_rw [expect_eq_sum_div_card]
  exact (tendsto_finsetSum s fun i _ ↦ h i).div_const _

private lemma cesaro_shift_avg {f : ℕ → ℂ} {B : ℝ} (hb : ∀ n, ‖f n‖ ≤ B)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => (𝔼 n ∈ range N, 𝔼 h ∈ range d, f (n+h)) -
      𝔼 n ∈ range N, f n) atTop (𝓝 0) := by
  have hd' : (range d).Nonempty := ⟨0, mem_range.mpr hd⟩
  have h := mean_tendsto (s := range d) (cesaro_shift hb)
  simp_rw [expect_sub_distrib, expect_const hd'] at h
  simpa only [expect_comm (range d)] using h

private lemma cesaro_rotate {f : ℕ → ℂ} {B : ℝ} (hb : ∀ n, ‖f n‖ ≤ B)
    (d : ℕ) {z : ℂ} (hz : z ≠ 1) (h : ∀ n, f (n+d) = z * f n) :
    Tendsto (fun N => 𝔼 n ∈ range N, f n) atTop (𝓝 0) := by
  have t := (cesaro_shift hb d).div_const (z - 1)
  rw [zero_div] at t
  refine t.congr fun N ↦ ?_
  simp_rw [h, ← mul_expect]
  rw [div_eq_iff (sub_ne_zero.mpr hz)]
  ring

/-- A form of van der Corput differencing. -/
private lemma cesaro_vdc {f : ℕ → ℂ} {B : ℝ} (hb : ∀ n, ‖f n‖ ≤ B)
    (C : ℂ)
    (hc : ∀ h k : ℕ, Tendsto (fun N => 𝔼 n ∈ range N, f (n+h) * conj (f (n+k)))
                          atTop (𝓝 (if h = k then C else 0))) :
    Tendsto (fun N => 𝔼 n ∈ range N, f n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Average d shifts. The smoothed mean has limiting square-norm at most Re C/d:
  -- by Cauchy-Schwarz it suffices to average pointwise squares (see hg).
  -- Smoothing does not change the mean asymptotically.
  have ht : Tendsto (fun d : ℕ => (C / d).re) atTop (𝓝 0) := by
    simp_rw [div_natCast_re]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨d, hd, hCd⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < (ε/2)^2 by positivity)))).exists
  have hdn : (range d).Nonempty := ⟨0, mem_range.mpr hd⟩
  let g n := 𝔼 h ∈ range d, f (n+h)
  have hg : Tendsto (fun N => 𝔼 n ∈ range N, ‖g n‖^2) atTop (𝓝 (C/d).re) := by
    have t := mean_tendsto (s := range d) (fun h ↦ mean_tendsto (s := range d) (hc h))
    have he : (𝔼 h ∈ range d, 𝔼 k ∈ range d, if h = k then C else 0) = C / d := by
      refine (expect_congr rfl (fun h hh ↦ ?_)).trans (expect_const hdn _)
      simp [expect_eq_sum_div_card, hh]
    rw [he] at t
    refine ((continuous_re.tendsto _).comp t).congr (fun N ↦ ?_)
    simp only [Function.comp_apply, expect_comm (range d) (range N)]
    rw [re_expect]
    refine expect_congr rfl (fun n _ ↦ ?_)
    have hh : conj (g n) = 𝔼 k ∈ range d, conj (f (n+k)) := by
      simp [g, expect_eq_sum_div_card]
    simp_rw [← mul_expect, ← hh, ← expect_mul]
    change (g n * conj (g n)).re = _
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
  have sh := (cesaro_shift_avg hb hd).norm
  rw [norm_zero] at sh
  filter_upwards [hg.eventually (gt_mem_nhds hCd),
    sh.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with N hg' hsh hN
  rw [dist_zero_right]
  refine (norm_le_norm_add_norm_sub (𝔼 n ∈ range N, g n) _).trans_lt ?_
  rw [← add_halves ε]
  refine add_lt_add (lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le ?_) hsh
  refine lt_of_le_of_lt ?_ hg'
  have hn : (range N).Nonempty := ⟨0, mem_range.mpr hN⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℝ)) 2).trans ?_
  simpa [expect_const hn] using
    expect_mul_sq_le_sq_mul_sq (range N) (fun n ↦ ‖g n‖) (fun _ ↦ 1)

private def ph (x : ℝ) : ℂ := exp (x * (2 * Real.pi * I))

private lemma ph_add (x y : ℝ) : ph (x+y) = ph x * ph y := by
  simp [ph, add_mul, exp_add]

private lemma ph_one (x : ℝ) : ph x = 1 ↔ ∃ n : ℤ, x = n := by
  have h : 2 * Real.pi * I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)) I_ne_zero
  rw [ph, exp_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  rw [mul_left_inj' h]
  exact_mod_cast Iff.rfl

private lemma ph_ne {x : ℝ} (h : Irrational x) : ph x ≠ 1 := by
  rw [Ne, ph_one]
  exact not_exists.mpr h.ne_int

private lemma ph_pair (x y : ℝ) : ph x * conj (ph y) = ph (x - y) := by
  simp [ph, ← exp_conj, ← exp_add, map_ofNat]
  congr 1
  ring

private lemma ph_norm (x : ℝ) : ‖ph x‖ = 1 := by
  simp [ph, norm_exp]

private lemma quadratic {a b : ℝ} (c : ℝ) (hirr : Irrational a ∨ Irrational b) :
    Tendsto (fun N => 𝔼 n ∈ range N, ph (a*n^2 + b*n + c)) atTop (𝓝 0) := by
  let P (n : ℕ) := a*n^2 + b*n + c
  have hb (n : ℕ) : ‖ph (P n)‖ ≤ 1 := (ph_norm _).le
  by_cases ha : Irrational a
  · apply cesaro_vdc hb 1
    intro h k
    simp_rw [ph_pair]
    split_ifs with hk
    · subst k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      simp [ph, expect_const (nonempty_range_iff.mpr hN.ne')]
    · have hi : Irrational (2*(h-(k : ℝ))*a) := by
        simpa using ha.intCast_mul (show 2*((h:ℤ)-k) ≠ 0 by omega)
      refine cesaro_rotate (fun _ ↦ (ph_norm _).le) 1 (ph_ne hi) (fun n ↦ ?_)
      rw [← ph_add]
      dsimp [P]
      push_cast
      ring_nf
  · obtain ⟨r, hr⟩ : a ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp ha
    have hm : (r.den : ℝ) * a = r.num := by
      rw [← hr, Rat.cast_def]
      field_simp
    apply cesaro_rotate hb r.den (ph_ne ((hirr.resolve_left ha).natCast_mul r.den_pos.ne'))
    intro n
    have he' : ph (r.num*(2*n+r.den)) = 1 :=
      (ph_one _).mpr ⟨r.num*(2*n+r.den), by push_cast; rfl⟩
    rw [show P (n+r.den) = r.den*b + P n + r.num*(2*n+r.den) by
      simp only [P, Nat.cast_add, ← hm]; ring, ph_add, ph_add, he', mul_one]

/-- Quadratic Weyl averaging on each progression. -/
lemma cesaro_schedule {d : ℕ} (hd : 0 < d) (r : ℕ) (u : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ range N, exp (I*u*schedule (d*n+r))) atTop
      (𝓝 (if u = 0 then 1 else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [h, expect_const (nonempty_range_iff.mpr hN.ne')]
  · have hi : Irrational (d*(d*(√2*u))) ∨ Irrational (d*u + 2*r*d*(√2*u)) := by
      by_cases ht : Irrational (√2*u)
      · exact .inl ((ht.natCast_mul hd.ne').natCast_mul hd.ne')
      · have hu : Irrational u := by
          rintro ⟨q,rfl⟩
          exact ht (irrational_sqrt_two.mul_ratCast (by exact_mod_cast h))
        obtain ⟨q,hq⟩ := not_not.mp ht
        right
        rw [← hq]
        simpa using (hu.natCast_mul hd.ne').add_ratCast (2*r*d*q)
    refine (quadratic ((r+√2*r^2)*u) hi).congr fun N ↦ expect_congr rfl (fun n _ ↦ ?_)
    rw [ph, schedule]
    push_cast
    congr 1
    ring

section

variable {G : Type} [Fintype G] [Nonempty G]

/-- Choice of a cyclic enumeration. -/
abbrev Cycle (G : Type) := Fin (Nat.card G) ≃ G

omit [Nonempty G] in
lemma Cycle.exists : Nonempty (Cycle G) := by
  exact ⟨(Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm⟩

def Cycle.atN (e : Cycle G) (n : ℕ) : G := e ⟨n % _, Nat.mod_lt _ Nat.card_pos⟩

variable (e : Cycle G)

lemma Cycle.at_AP (r : Fin (Nat.card G)) (n : ℕ) : e.atN (Nat.card G*n+r) = e r := by
  unfold Cycle.atN
  simp [-Nat.card_eq_fintype_card, Nat.mod_eq_of_lt r.isLt]

/-- If a mean limit exists per color, average over the colors. -/
lemma Cycle.cesaro {f : ℕ → ℂ} (v : G → ℂ)
    (h : ∀ r : Fin (Nat.card G),
      Tendsto (fun N ↦ 𝔼 n ∈ range N, f (Nat.card G*n+r)) atTop (𝓝 (v (e r)))) :
    Tendsto (fun N ↦ 𝔼 n ∈ range N, f n) atTop (𝓝 (𝔼 g, v g)) := by
  let d := Nat.card G
  have hd : 0 < d := Nat.card_pos
  let m (r : Fin d) (N : ℕ) := (N + (d-1-r))/d
  have hm (r : Fin d) (n N : ℕ) : n < m r N ↔ d*n+r < N := by
    rw [Nat.lt_div_iff_mul_lt hd, mul_comm n]
    omega
  rw [expect_eq_sum_div_card, ← e.sum_comp v, div_eq_mul_inv, sum_mul, card_univ, ← Nat.card_eq_fintype_card]
  suffices ht : ∀ r : Fin d, Tendsto (fun N ↦ (∑ n ∈ range (m r N), f (d*n+r)) * (N : ℂ)⁻¹)
      atTop (𝓝 (v (e r) * (d : ℂ)⁻¹)) by
    refine (tendsto_finsetSum univ (fun r _ ↦ ht r)).congr (fun N ↦ ?_)
    rw [← sum_mul, expect_eq_sum_div_card, card_range, div_eq_mul_inv, sum_sigma']
    congr 1
    refine sum_bij' (fun i _ ↦ d*i.2 + i.1)
      (fun n _ ↦ ⟨⟨n%d, Nat.mod_lt n hd⟩, n/d⟩) ?_ ?_ ?_ (fun n _ ↦ Nat.div_add_mod n d) (fun _ _ ↦ rfl)
    · rintro ⟨r,n⟩
      simp [hm]
    · simp [hm, Nat.div_add_mod]
    · rintro ⟨r,n⟩ -
      simp [Nat.mul_add_div hd, Nat.mod_eq_of_lt r.isLt, Nat.div_eq_of_lt r.isLt]
  intro r
  have htop : Tendsto (m r) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_gt_atTop (d*b+r)).mono fun N hN ↦ ((hm r b N).2 hN).le
  have ht : Tendsto (fun N ↦ (m r N : ℝ) / N) atTop (𝓝 (d : ℝ)⁻¹) := by
    refine tendsto_const_nhds.congr_dist ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1:ℝ)))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h₁ : (m r N : ℝ)*d ≤ N+d := by
      exact_mod_cast (Nat.div_mul_le_self (N + (d-1-r)) d).trans (by omega)
    have h₂ : (N:ℝ) ≤ m r N*d+d := by
      exact_mod_cast (Nat.le_add_right N (d-1-r)).trans (Nat.lt_div_mul_add hd).le
    rw [Real.dist_eq, abs_le]
    constructor <;> field_simp <;> linarith
  have hc := ht.ofReal
  push_cast at hc
  refine (((h r).comp htop).mul hc).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with N hN
  rw [Function.comp_apply, expect_eq_sum_div_card, card_range, div_eq_mul_inv _ (N : ℂ),
    ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hN.ne')]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery
