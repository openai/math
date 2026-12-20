module
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Topology Classical

namespace Foam

open Set

/-! ## Grid telescope -/

private theorem grid {ε L C U : ℝ} (he : 0 < ε) (hL : 1 < L) (hC : 0 < C) :
    ∃ h : ℝ, 0 < h ∧ ∀ {n : ℕ} {m : ℝ} (F R : ℕ → ℝ → ℝ), 0 < m → n * m = 1 →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, R j s ∈ Icc 0 U) →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
        dist (F j s) (F j t) ≤ (t - s) * C) →
      (∀ j, j < n → ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
        dist (F j (s+m)) (F (j+1) s) ≤ m * (C * (R j s - R j (s+h)) + ε/8)) →
      dist (F 0 1) (F n 0) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C * U / (ε/8)))
  have hN0 := (max_lt_iff.mp hN).1
  have hN1 := (div_lt_iff₀ (by positivity : 0 < ε/8)).mp (max_lt_iff.mp hN).2
  obtain ⟨h, hh, hL', he'⟩ : ∃ h : ℝ, 0 < h ∧ 1 + N*h < L ∧ N*h*C < ε/4 := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, 1 + N*h < L :=
      (show Continuous (fun h : ℝ => 1 + N*h) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, N*h*C < ε/4 :=
      (show Continuous (fun h : ℝ => N*h*C) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using (show 0 < ε/4 by positivity)))
    exact (Eventually.and (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
      (h1.and h2)).exists
  refine ⟨h, hh, ?_⟩
  intro n m F R hm hnm hR hlip hstep
  let s (j i : ℕ) := 1 - j*m + i*h
  have hs {j i} (hj : j ≤ n) (hi : i ≤ N) : s j i ∈ Icc 0 L := by
    constructor
    · exact add_nonneg (sub_nonneg.mpr (le_trans (by gcongr) hnm.le)) (by positivity)
    unfold s
    exact le_trans (add_le_add (sub_le_self _ (by positivity)) (by gcongr)) hL'.le
  let Y (j : ℕ) := ∑ i ∈ Finset.range N, F j (s j i)
  have hY (j : ℕ) (hj : j < n) : dist (Y j) (Y (j+1)) ≤ m * (N * (ε/4)) := by
    let r (i : ℕ) := R j (s (j+1) i)
    have hb : r 0 - r N ≤ U :=
      sub_le_self _ (hR j hj.le _ (hs hj le_rfl)).1 |>.trans
        (hR j hj.le _ (hs hj (Nat.zero_le _))).2
    calc
      _ ≤ ∑ i ∈ Finset.range N, dist (F j (s j i)) (F (j+1) (s (j+1) i)) :=
        dist_sum_sum_le ..
      _ ≤ ∑ i ∈ Finset.range N, m * (C * (r i - r (i+1)) + ε/8) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have e : s (j+1) (i+1) = s (j+1) i + h := by unfold s; push_cast; ring
        unfold r
        rw [e, show s j i = s (j+1) i + m by unfold s; push_cast; ring]
        exact hstep j hj _ (hs hj hi.le) (e ▸ hs hj hi)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hm.le
        linarith only [hN1, mul_le_mul_of_nonneg_left hb hC.le]
  have htotal : dist (Y 0) (Y n) ≤ N * (ε/4) := by
    apply (dist_le_range_sum_dist Y n).trans
    apply (Finset.sum_le_sum (fun j hj => hY j (Finset.mem_range.mp hj))).trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnm, one_mul]
  have hend (j) (hj : j ≤ n) : dist (N * F j (s j 0)) (Y j) ≤ N * (ε/4) := by
    rw [show (N : ℝ) * F j (s j 0) = ∑ _i ∈ Finset.range N, F j (s j 0) by simp]
    apply (dist_sum_sum_le ..).trans
    rw [show (N : ℝ) * (ε/4) = ∑ _i ∈ Finset.range N, (ε/4) by simp]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := (Finset.mem_range.mp hi).le
    have hs' : s j 0 ≤ s j i := by unfold s; gcongr; exact Nat.zero_le _
    apply (hlip j hj _ (hs hj (Nat.zero_le _)) _ (hs hj hi) hs').trans
    rw [show s j i - s j 0 = i*h by simp [s]]
    exact le_trans (by gcongr) he'.le
  rw [← show s 0 0 = 1 by simp [s]]
  conv => lhs; arg 2; rw [← show s n 0 = 0 by simp [s, hnm]]
  apply (mul_lt_mul_iff_right₀ hN0).mp
  rw [Real.dist_eq, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, mul_sub, ← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle4 _ (Y 0) (Y n) _)
  rw [dist_comm (Y n)]
  linarith only [hend 0 (Nat.zero_le _), hend n le_rfl, htotal, mul_pos hN0 he]

/-! ## Transport with prefactor -/

def g (k s : ℝ) : ℝ := 1 + k * s

def z (k s : ℝ) : ℝ := s / g k s

@[fun_prop] theorem continuous_g (k : ℝ) : Continuous (g k) := by
  unfold g; fun_prop

theorem z_sub {k s t : ℝ} (hs : 0 < g k s) (ht : 0 < g k t) :
    z k t - z k s = (t-s) / (g k s * g k t) := by
  unfold z
  field_simp
  unfold g
  ring

private def coeff (a : ℕ) (k s t : ℝ) : ℝ :=
  g k t ^ a / (g k s * g k t)

private def flux (a : ℕ) (k s t v r : ℝ) : ℝ :=
  k * v * ∑ i ∈ Finset.range a, (g k t ^ i * g k s ^ (a - 1 - i))
    - coeff a k s t * r

private theorem flux_secant {a : ℕ} {k s t v w r : ℝ}
    (hs : 0 < g k s) (ht : 0 < g k t)
    (h : v - w = (z k t - z k s) * r) :
    g k t ^ a * w - g k s ^ a * v = (t-s) * flux a k s t v r := by
  have hpow := geom_sum₂_mul (g k t) (g k s) a
  rw [show g k t - g k s = k * (t-s) by unfold g; ring] at hpow
  rw [z_sub hs ht] at h
  unfold flux coeff
  linear_combination -(g k t ^ a)*h - v*hpow

private theorem flux_leaf {a : ℕ} {k m s v w r : ℝ}
    (hs : 0 < g k s)
    (h : w = (1 + a*k*m/g k s)*v - m/(g k s)^2*r) :
    g k s ^ a * w - g k s ^ a * v = m * flux a k s s v r := by
  rw [h, flux, coeff, geom_sum₂_self]
  cases a with
  | zero => simp [pow_two]; ring
  | succ a =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

private theorem flux_bounds (a : ℕ) (U : ℝ) {k L ε : ℝ}
    (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (he : 0 < ε) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      ∀ v ∈ Icc 0 U, ∀ r ∈ Icc 0 U,
      |flux a k s t v r| ≤ C ∧
      (dist t s < δ → ∀ r',
        dist (flux a k s t v r) (flux a k s s v r') ≤ C * dist r r' + ε) := by
  let X := (Icc (0:ℝ) L) ×ˢ ((Icc (0:ℝ) L) ×ˢ (Icc 0 U ×ˢ Icc 0 U))
  have hx : IsCompact X :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (x : ℝ × ℝ × ℝ × ℝ) := flux a k x.1 x.2.1 x.2.2.1 x.2.2.2
  have hf : ContinuousOn f X := by
    unfold f flux coeff
    fun_prop (disch := exact fun x h => (mul_pos (hg _ h.1) (hg _ h.2.1)).ne')
  have hc : ContinuousOn (fun s => coeff a k s s) (Icc 0 L) := by
    unfold coeff
    fun_prop (disch := exact fun s h => (mul_pos (hg _ h) (hg _ h)).ne')
  obtain ⟨B, hB⟩ := hx.exists_bound_of_continuousOn hf
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hx.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨C, hC⟩ := exists_gt (max (max B D) 0)
  rw [max_lt_iff, max_lt_iff] at hC
  refine ⟨C, δ, hC.2, hδ, fun s hs t ht v hv r hr => ⟨?_, ?_⟩⟩
  · exact (hB (s,t,v,r) ⟨hs, ht, hv, hr⟩).trans hC.1.1.le
  intro hst r'
  rw [add_comm]
  apply (dist_triangle _ (flux a k s s v r) _).trans
  apply add_le_add
  · exact (h (s,t,v,r) ⟨hs, ht, hv, hr⟩ (s,s,v,r) ⟨hs, hs, hv, hr⟩
      (by simpa [Prod.dist_eq, hδ])).le
  rw [Real.dist_eq, flux, flux, sub_sub_sub_cancel_left, ← mul_sub,
    abs_mul, abs_sub_comm, Real.dist_eq]
  exact mul_le_mul_of_nonneg_right ((hD s hs).trans hC.1.2.le) (abs_nonneg _)

theorem transport (a : ℕ) (U : ℝ) {k L ε : ℝ} (he : 0 < ε) (hL : 1 < L)
    (hg : ∀ s ∈ Icc 0 L, 0 < g k s) :
    ∃ h η δ : ℝ, 0 < h ∧ 0 < η ∧ 0 < δ ∧
      ∀ (n : ℕ) (m : ℝ) (V R : ℕ → ℝ → ℝ), 0 < m → m < δ → n * m = 1 →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, V j s ∈ Icc 0 U ∧ R j s ∈ Icc 0 U) →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s < t →
        ∃ r ∈ Icc (R j t) (R j s), V j s - V j t = (z k t - z k s) * r) →
      (∀ j, j < n → ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
        ∃ r ∈ Icc (R j (s+h) - η) (R j s),
          V (j+1) s = (1 + a*k*m/g k s)*V j s - m/(g k s)^2*r) →
      dist (g k 1 ^ a * V 0 1) (V n 0) < ε := by
  obtain ⟨C, δ, hC, hδ, hbounds⟩ := flux_bounds a U hg
    (show 0 < ε/16 by positivity)
  obtain ⟨h, hh, hgrid⟩ := grid (U := U) he hL hC
  let η := (ε/16)/C
  have hη : 0 < η := by unfold η; positivity
  refine ⟨h, η, min h δ, hh, hη, by positivity, ?_⟩
  intro n m V R hm hd hnm hval hsec hleaf
  let F (j : ℕ) (s : ℝ) := g k s ^ a * V j s
  change dist (F 0 1) _ < _
  rw [← show F n 0 = V n 0 by simp [F, g]]
  apply hgrid F R hm hnm (fun j hj s hs => (hval j hj s hs).2)
  · intro j hj s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · simp
    obtain ⟨r, hr, e⟩ := hsec j hj s hs t ht hst
    unfold F
    rw [dist_comm, Real.dist_eq, flux_secant (hg s hs) (hg t ht) e, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hst.le)]
    exact mul_le_mul_of_nonneg_left
      (hbounds s hs t ht _ (hval j hj s hs).1 r
        ⟨(hval j hj t ht).2.1.trans hr.1, hr.2.trans (hval j hj s hs).2.2⟩).1
      (sub_nonneg.mpr hst.le)
  intro j hj s hs hsh
  let t := s+m
  have hst : s < t := lt_add_of_pos_right _ hm
  have hth : t < s+h := by unfold t; gcongr; exact (lt_min_iff.mp hd).1
  have ht : t ∈ Icc 0 L := ⟨hs.1.trans hst.le, hth.le.trans hsh.2⟩
  obtain ⟨r, hr, e⟩ := hsec j hj.le s hs t ht hst
  obtain ⟨r', hr', e'⟩ := hleaf j hj s hs hsh
  have hrr : dist r r' ≤ R j s - R j (s+h) + η := by
    obtain ⟨_, hr0, -⟩ := hsec j hj.le t ht _ hsh hth
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith only [hr.2, hr'.1], by linarith only [hr'.2, hr0.1.trans hr0.2, hr.1, hη]⟩
  change dist (F j t) (F (j+1) s) ≤ _
  rw [Real.dist_eq, ← sub_sub_sub_cancel_right _ _ (F j s)]
  unfold F
  have hts : t-s = m := add_sub_cancel_left ..
  rw [flux_secant (hg s hs) (hg t ht) e, flux_leaf (hg s hs) e', hts,
    ← mul_sub, abs_mul, abs_of_pos hm, ← Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have hδ' : dist t s < δ := by rw [Real.dist_eq, hts, abs_of_pos hm]; exact (lt_min_iff.mp hd).2
  refine ((hbounds s hs t ht _ (hval j hj.le s hs).1 r
    ⟨(hval j hj.le t ht).2.1.trans hr.1, hr.2.trans (hval j hj.le s hs).2.2⟩).2 hδ' r').trans ?_
  have heq : C * η = ε/16 := mul_div_cancel₀ _ hC.ne'
  linarith only [mul_le_mul_of_nonneg_left hrr hC.le, heq]

/-! ## Auxiliary uniform estimates -/

theorem exists_interval {k : ℝ} (hk : 0 < 1 + k) :
    ∃ L > 1, ∀ s ∈ Icc 0 L, 0 < g k s := by
  have h : ∀ᶠ L in 𝓝[>] (1:ℝ), 0 < g k L :=
    (continuous_g k).continuousWithinAt.eventually (lt_mem_nhds (by simpa [g]))
  obtain ⟨L, hg, hL⟩ := (h.and
    (show ∀ᶠ L in 𝓝[>] (1:ℝ), 1 < L from self_mem_nhdsWithin)).exists
  refine ⟨L, hL, fun s hs => ?_⟩
  rcases le_total k 0 with h | h
  · exact hg.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left hs.2 h))
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h hs.1)

theorem z_step {k L h : ℝ} (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (hh : 0 < h) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
      τ ≤ z k (s+h) - z k s := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (continuous_g k).continuousOn
  obtain ⟨C, hC⟩ := exists_gt (max B 0)
  rw [max_lt_iff] at hC
  have hc : 0 < C := hC.2
  have hub (s) (hs : s ∈ Icc 0 L) : g k s ≤ C :=
    (le_abs_self _).trans ((hB s hs).trans hC.1.le)
  refine ⟨h / (C*C), by positivity, fun s hs ht => ?_⟩
  rw [z_sub (hg _ hs) (hg _ ht), add_sub_cancel_left]
  exact div_le_div_of_nonneg_left hh.le (mul_pos (hg _ hs) (hg _ ht))
    (mul_le_mul (hub _ hs) (hub _ ht) (hg _ ht).le hc.le)

def slot (a : ℕ) (k s m : ℝ) : ℝ := g k s ^ 2 / m + a * k * g k s

theorem slot_ge (a : ℕ) {k L : ℝ} (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 L, T ≤ slot a k s (n : ℝ)⁻¹ := by
  have hc : ContinuousOn (fun s => (T - a * k * g k s) / g k s ^ 2) (Icc 0 L) := by
    fun_prop (disch := exact fun s h => pow_ne_zero _ (hg _ h).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)]
    with n hn s hs
  rw [slot, div_inv_eq_mul, ← sub_le_iff_le_add, ← div_le_iff₀' (pow_pos (hg _ hs) 2)]
  exact (le_abs_self _).trans ((hB s hs).trans hn)

end Foam

end OAI.NumberTheory.BSD.RADCOM.C09
