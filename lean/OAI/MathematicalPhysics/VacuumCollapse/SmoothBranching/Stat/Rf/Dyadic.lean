module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Dyadic sums and rates

* `wt_sum`: any negative power of weight is dyadically summable.
* Comparisons between scales, frequency weights and slow buffers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section

open Ultra

/-! ## Summable weights -/

/-- A bounded discrete primitive used to sum the two tails of a weight. -/
private def primitive (s M p : ℝ) : ℝ :=
  if p ≤ M then (M / p)^s else 3 - (p / M)^s

private theorem pow_le_one {s x y : ℝ} (hs : s < 0) (hy : 0 < y) (h : y ≤ x) :
    (x / y)^s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hy).mpr h) hs.le

private theorem primitive_range {s M p : ℝ} (hs : s < 0) (hM : 0 < M) (hp : 0 < p) :
    primitive s M p ∈ Set.Icc 0 3 := by
  unfold primitive
  split
  next h =>
    exact ⟨by positivity, (pow_le_one hs hp h).trans (by norm_num)⟩
  next h =>
    exact ⟨sub_nonneg.mpr ((pow_le_one hs hM (le_of_not_ge h)).trans (by norm_num)),
      sub_le_self _ (by positivity)⟩

private theorem primitive_step {s M p : ℝ} (hs : s < 0) (hM : 0 < M) (hp : 0 < p) :
    (1 - (2 : ℝ)^s) * wt M p ^ s ≤ primitive s M (p * 2) - primitive s M p := by
  have hp₂ : p ≤ p * 2 := le_mul_of_one_le_right hp.le one_le_two
  have hc : 0 ≤ 1 - (2 : ℝ)^s :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two hs.le)
  unfold primitive
  by_cases h : p ≤ M
  · rw [ite_eq_left h]; split
    · have hwt : M / (p * 2) ≤ wt M p :=
        (div_le_div_of_nonneg_left hM.le hp hp₂).trans (le_add_of_nonneg_left (by positivity))
      rw [show M / p = 2 * (M / (p * 2)) by ring,
        Real.mul_rpow zero_le_two (by positivity), ← one_sub_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hwt hs.le) hc
    · have h1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_wt hM hp) hs.le
      refine ((mul_le_mul_of_nonneg_left h1 hc).trans ?_)
      linarith only [pow_le_one hs hp h, pow_le_one hs hM (show M ≤ p * 2 from le_of_not_ge ‹_›),
        show 0 ≤ (2 : ℝ)^s by positivity]
  · rw [ite_eq_right h, ite_eq_right (not_le.mpr ((lt_of_not_ge h).trans_le hp₂)),
      sub_sub_sub_cancel_left,
      show p * 2 / M = 2 * (p / M) by ring,
      Real.mul_rpow zero_le_two (by positivity), ← one_sub_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_wt hM.le hp.le) hs.le) hc

public section

theorem sum_wt_le (r : ℝ) {s M : ℝ} (hs : s < 0) (hM : 0 < M) :
    ∑ p ∈ powers r, wt M p ^ s ≤ 3 / (1 - (2 : ℝ)^s) := by
  have hc : 0 < 1 - (2 : ℝ)^s :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs)
  rw [le_div_iff₀' hc, Finset.mul_sum, sum_powers]
  let n := binary r + 1
  let F (j : ℕ) := primitive s M (2 ^ j)
  calc
    _ ≤ ∑ j ∈ Finset.range n, (F (j+1) - F j) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [F]
        rw [pow_succ]
        exact primitive_step hs hM (by positivity)
    _ = F n - F 0 := Finset.sum_range_sub F _
    _ ≤ F n := sub_le_self _ (primitive_range hs hM (by positivity)).1
    _ ≤ 3 := (primitive_range hs hM (by positivity)).2

/-- Dyadic sum is bounded, for any budget. -/
theorem wt_sum (b : Budget) (r : Hy ℝ) {M : Hy ℝ} (hM : Ev (0 < M)) {s : ℝ} (hs : s < 0) :
    (∑ p ∈ powers r, wt M p ^ s) ≲[b] 1 := by
  have nn : Ev (0 ≤ ∑ p ∈ powers r, wt M p ^ s) :=
    hM.mono fun h => Finset.sum_nonneg fun _ hp => Real.rpow_nonneg
      (wt_pos h (zero_lt_one.trans_le (one_le_of_mem_powers hp))).le _
  exact b.of_bound ((Bound.of_le nn (hM.mono (sum_wt_le _ hs))).trans (.const _))

/-! ## Weight comparisons -/

section

variable {b : Budget} {p q M : Hy ℝ}

theorem wt_positive (hp : Ev (0 < p)) (hq : Ev (0 < q)) : Ev (0 < wt p q) :=
  (hp.and hq).mono fun h => wt_pos h.1 h.2

theorem wt_lower (hp : Ev (0 < p)) (hq : Ev (0 < q)) : Ev (1 ≤ wt p q) :=
  (hp.and hq).mono fun h => one_le_wt h.1 h.2

theorem wt_small_iff (hp : Ev (0 < p)) (hq : Ev (0 < q)) :
    wt p q ≲[b] 1 ↔ p ≐[b] q := by
  unfold wt
  constructor <;> intro h <;> fgrow [h, hp, hq]

theorem wt_same (hp : Ev (0 < p)) (hq : Ev (0 < q)) (hM : Ev (0 < M)) (h : p ≐[b] q) :
    wt M p ≐[b] wt M q := by
  unfold wt
  fgrow [hp, hq, hM, h]

theorem wt_large (hp : Ev (0 < p)) (hq : Ev (0 < q)) (h : ¬ p ≐[b] q) : 1 ≺[b] wt p q :=
  mt (wt_small_iff hp hq).mp h

/-- Level-zero powers preserve every budget. -/
theorem powers_zero (b : Budget) : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  exact (Budget.Bound.of_ev_eq (hn.mono fun h => congrArg (x ^ ·) h)).trans
    (Budget.PowClosed.const n hx)

theorem rpow_same (h : p ≐[b] q) (hp : Ev (0 < p)) (hq : Ev (0 < q)) (s : ℝ) :
    p ^ s ≐[b] q ^ s :=
  h.rpow (powers_zero _) (.const _) hp hq

theorem rpow_same_one (h : p ≐[b] 1) (hp : Ev (0 < p)) (s : ℝ) : p ^ s ≐[b] 1 := by
  simpa only [Real.one_rpow] using rpow_same h hp (.of_forall zero_lt_one) s

theorem wt_rpow_same (hp : Ev (0 < p)) (hq : Ev (0 < q))
    (hM : Ev (0 < M)) (h : p ≐[b] q) (s : ℝ) : wt M p ^ s ≐[b] wt M q ^ s :=
  rpow_same (wt_same hp hq hM h) (wt_positive hM hp) (wt_positive hM hq) _

theorem wt_rpow_same_one (hp : Ev (0 < p)) (hq : Ev (0 < q)) (h : p ≐[b] q) (s : ℝ) :
    wt p q ^ s ≐[b] 1 :=
  rpow_same_one ⟨(wt_small_iff hp hq).mpr h,
    .of_le (.of_forall zero_le_one) (wt_lower hp hq)⟩ (wt_positive hp hq) _

end

/-! ## Number of scales and slow buffers -/

theorem card_powers_le {r : ℝ} (hr : 1 ≤ r) :
    ((powers r).card : ℝ) ≤ Real.log r / Real.log 2 + 1 := by
  rw [card_powers, Nat.cast_add, Nat.cast_one, add_le_add_iff_right,
    le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (binary_spec hr).1

variable [Freq]
local notation "N" => Freq.N

theorem dyads_card_log : ↑(dyads N).card ≲ Real.log N := by
  have h : Ev (((dyads N).card : ℝ) ≤
      (Real.log 8 + 2 * Real.log N) / Real.log 2 + 1) := by
    filter_upwards [Freq.huge.one_lt] with _ h
    have hn := zero_lt_one.trans h
    refine (card_powers_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.le))).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  refine (Bound.of_le (.of_forall (Nat.cast_nonneg _)) h).trans ?_
  fgrow [Freq.huge.log.one_lt, Real.log_pos one_lt_two]

theorem log_soft : Real.log N ≐ₛ 1 :=
  ⟨Freq.huge.log_subpow, Budget.Bound.of_le (.of_forall zero_le_one)
    (Freq.huge.log.one_lt.mono le_of_lt)⟩

theorem dyads_card : ↑(dyads N).card ≲ₛ 1 :=
  (subpow.of_bound dyads_card_log).trans log_soft.1

theorem log_large [Later] : 1 ≺[sharp] Real.log N :=
  sharp_huge Later.huge.log

theorem log_pos : Ev (0 < Real.log N) := Freq.huge.log.pos

theorem radius_pos : Ev (0 < radius N) := Freq.huge.log.log.log.log.pos

theorem radius_large [Later] : 1 ≺[sharp] radius N :=
  sharp_huge radius_huge

section
omit [Freq]

/-- Exponentiating a little-log cost. -/
theorem exp_subpow {H x : Hy ℝ} (h : Huge 0 H) (hx : x ≺ Real.log H) :
    Real.exp x ≲[Budget.subpow 0 H] 1 := by
  rw [Budget.bound_one, h.subpow_ok_iff]
  intro e he hp
  obtain ⟨c, hc⟩ := std_zero_iff.mp he
  have hle : Ev (x ≤ Real.log H * e) := by fgrow [hx, hc, hp, h.log.pos]
  filter_upwards [hle, h.pos] with _ hx' hH
  rw [Real.rpow_def_of_pos hH, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr hx'

theorem log_self {H : Hy ℝ} (h : Huge 0 H) : Real.log H ≲ H :=
  Bound.of_le (h.log.pos.mono le_of_lt) (h.pos.mono fun h => Real.log_le_self h.le)

/-- Subpowers lose to powers even at the sharp budget, for a huge base. -/
theorem small_rpow {H x : Hy ℝ} (h : Huge 2 H)
    (hx : x ≲[Budget.subpow 0 H] 1) {s : ℝ} (hs : 0 < s) :
    x ≺[sharp] H ^ s := by
  have g := h.of_level (show 0 ≤ 2 from Nat.zero_le _)
  have le := (g.le_subpow_iff (powers_zero sharp)).mpr (sharp_huge h)
  exact fun h' => g.one_strict_rpow (.const s) (.of_forall hs) ((h'.mono le).trans hx)

end

private theorem radius_three : radius N ≲ Real.log (Real.log (Real.log N)) :=
  log_self Freq.huge.log.log.log

private theorem radius_two : radius N ≲ Real.log (Real.log N) :=
  radius_three.trans (log_self Freq.huge.log.log)

private theorem radius_one : radius N ≲ Real.log N :=
  radius_two.trans (log_self Freq.huge.log)

private theorem radius_lower (b : Budget) : 1 ≲[b] radius N :=
  Budget.Bound.of_le (.of_forall zero_le_one) (Freq.huge.log.log.log.log.one_lt.mono le_of_lt)

theorem radius_soft : radius N ≐ₛ 1 :=
  ⟨(subpow.of_bound radius_one).trans log_soft.1, radius_lower _⟩

theorem exp_soft {x : Hy ℝ} (hx : x ≺ Real.log N) :
    Real.exp x ≲ₛ 1 :=
  exp_subpow Freq.huge hx

theorem radius_rpow_log [Later] (a : ℝ) {s : ℝ} (hs : 0 < s) :
    radius N ^ a ≺[sharp] Real.log N ^ s := by
  have h : radius N ≐[Budget.subpow 0 (Real.log N)] 1 :=
    ⟨(Budget.of_bound _ radius_two).trans Freq.huge.log.log_subpow, radius_lower _⟩
  exact small_rpow Later.huge.log (rpow_same_one h radius_pos a).1 hs

theorem radius_log [Later] {s : ℝ} (hs : 0 < s) :
    radius N ≺[sharp] Real.log N ^ s := by
  simpa only [Real.rpow_one] using radius_rpow_log 1 hs

theorem exp_radius_log [Later] {x : Hy ℝ} (a : ℝ) (hx : x ≲[sharp] radius N ^ a)
    {s : ℝ} (hs : 0 < s) : Real.exp x ≺[sharp] Real.log N ^ s := by
  have h : radius N ≐[Budget.subpow 0 (Real.log (Real.log N))] 1 :=
    ⟨(Budget.of_bound _ radius_three).trans Freq.huge.log.log.log_subpow, radius_lower _⟩
  have h' := small_rpow Later.huge.log.log (rpow_same_one h radius_pos a).1 zero_lt_one
  simp only [Real.rpow_one] at h'
  have h'' : x ≺[sharp] Real.log (Real.log N) := fun g => h' (g.trans hx)
  exact small_rpow Later.huge.log (exp_subpow Freq.huge.log h''.strict) hs

/-! ## Frequency scales -/

variable {p q : Hy ℝ}

theorem Dyad.scale (h : Dyad p) : Scale p :=
  ⟨h.pos, Budget.Bound.of_le (.of_forall zero_le_one) h.one_le,
    by fgrow [h.upper, h.pos, Freq.huge.one_lt]⟩

theorem Dyad.tame (h : Dyad p) : Tame p := h.scale.tame

theorem wt_tame (hp : Scale p) (hq : Scale q) : Tame (wt p q) :=
  ⟨(wt_small_iff hp.pos hq.pos).mpr
    ⟨hp.tame.1.trans hq.tame.2, hq.tame.1.trans hp.tame.2⟩,
    Budget.Bound.of_le (.of_forall zero_le_one) (wt_lower hp.pos hq.pos)⟩

theorem Dyad.wpos (h : Dyad p) : Ev (0 < wt N p) := wt_positive Freq.huge.pos h.pos

theorem Dyad.wlower (h : Dyad p) : Ev (1 ≤ wt N p) := wt_lower Freq.huge.pos h.pos

theorem Dyad.wtame (h : Dyad p) : Tame (wt N p) := wt_tame Freq.scale h.scale

theorem Dyad.wpow (h : Dyad p) (s : ℝ) : Tame (wt N p ^ s) :=
  h.wtame.rpow_posBase h.wpos _

theorem wt_tiny {x A : Hy ℝ} (hp : Ev (0 < p)) (hq : Ev (0 < q)) (h : ¬ p ≐ₛ q)
    (ha : A ≲[poly] 1) (hr : ∀ s : ℝ, x ≲ₛ A * wt p q ^ s) : Tiny x := by
  apply tiny_of_growth (wt_large hp hq h) ha
  intro k
  have rw := hr (-k)
  simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at rw
  have hp' : Ev (0 < wt p q ^ k) := (wt_positive hp hq).mono fun h => pow_pos h _
  fgrow [rw, hp']

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
