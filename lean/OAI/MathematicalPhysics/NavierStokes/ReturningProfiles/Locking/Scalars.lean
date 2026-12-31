module

public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Decay

/-!
# Normalization and interpolation

* Lemma 10.2 of Paper V and the normalization argument in §10.
* For completeness, also Lemma 11.2 (not needed elsewhere: we work
  directly with quadratic remainders / finite differences).
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Filter Topology Set Real

/-! ## Slowly varying majorants -/

variable {D : ℕ → ℝ} {M : ℝ}

/-- One scale of Lemma 10.2; choose the threshold high enough also
to force a near-maximizer beyond any prescribed index. -/
theorem majorant (hM : 0 ≤ M) (bd : ∀ n, D n ≤ M)
    (slow : ¬ ∃ C : ℝ, ∃ γ : ℝ, 0 < γ ∧ ∀ n, D n ≤ C * exp (-γ * n))
    (a : ℕ) {γ : ℝ} (g : 0 < γ) :
    ∃ (σ : ℕ → ℝ) (i : ℕ),
      (∀ n, 0 < σ n) ∧
      IsLUB (range fun n => D n / σ n) 1 ∧
      (∀ n, σ (n + 1) / σ n ∈ Icc (exp (-γ)) 1) ∧
      (∀ n ≤ a, a ≤ σ n) ∧
      a ≤ i ∧ D i / σ i ∈ Icc (1 - γ) 1 := by
  push Not at slow
  let c := max (a : ℝ) (2 * M) / exp (-γ * a)
  obtain ⟨r, hr⟩ := slow c γ g

  let w (n : ℕ) := max (exp (-γ * r)) (exp (-γ * n))
  have p (n) : 0 < w n := (exp_pos _).trans_le (le_max_left ..)
  let S := ⨆ n, D n / w n
  have sup : IsLUB (range fun n => D n / w n) S := isLUB_ciSup (by
    use M / exp (-γ * r)
    rintro _ ⟨n, rfl⟩
    exact div_le_div₀ hM (bd n) (exp_pos _) (le_max_left ..))
  have large : c < S := by
    apply lt_of_lt_of_le _ (sup.1 (mem_range_self r))
    rw [lt_div_iff₀ (p _)]
    simpa only [w, max_self] using hr
  have pos : 0 < S := (by unfold c; positivity : 0 ≤ c).trans_lt large

  let σ n := w n * S
  have pos' n : 0 < σ n := mul_pos (p _) pos
  have early n (hn : n ≤ a) : max (a : ℝ) (2 * M) ≤ σ n := by
    apply ((div_lt_iff₀' (exp_pos _)).mp large).le.trans
    exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hn) (neg_nonpos.mpr g.le))).trans
        (le_max_right ..)) pos.le
  have one : IsLUB (range fun n => D n / σ n) 1 := by
    unfold σ
    simp_rw [← div_div]
    constructor
    · rintro _ ⟨n, rfl⟩
      exact (div_le_one pos).mpr (sup.1 (mem_range_self n))
    · intro x hx
      apply le_of_mul_le_mul_right _ pos
      rw [one_mul]
      apply sup.2
      rintro _ ⟨n, rfl⟩
      exact (div_le_iff₀ pos).mp (hx (mem_range_self n))

  obtain ⟨_, ⟨i, rfl⟩, hi, hi'⟩ := one.exists_between
    (show max (1 - γ) (1 / 2) < 1 by exact max_lt (sub_lt_self _ g) (by norm_num))
  obtain ⟨near, half⟩ := max_lt_iff.mp hi
  refine ⟨σ, i, pos', one, ?_, fun n hn => (le_max_left ..).trans (early n hn),
    ?_, near.le, hi'⟩
  · intro n
    unfold σ
    rw [mul_div_mul_right _ _ pos.ne']
    have dec : exp (-γ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr g.le)
    rw [mem_Icc, le_div_iff₀ (p n), div_le_one (p n)]
    unfold w
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm _ (-γ), exp_add,
      mul_max_of_nonneg _ _ (exp_pos _).le]
    exact ⟨max_le_max (mul_le_of_le_one_left (exp_pos _).le dec) le_rfl,
      max_le_max le_rfl (mul_le_of_le_one_left (exp_pos _).le dec)⟩
  · by_contra! h
    linarith only [(lt_div_iff₀ (pos' _)).mp half, bd i,
      (le_max_right ..).trans (early i h.le)]

/-- Paper V Lemma 10.2. Sequences reindexed starting at 0. -/
public theorem slowly_varying (nn : ∀ n, 0 ≤ D n) (bd : BddAbove (range D))
    (slow : ¬ ∃ C : ℝ, ∃ γ : ℝ, 0 < γ ∧ ∀ n, D n ≤ C * exp (-γ * n)) :
    ∃ (σ : ℕ → ℕ → ℝ) (i : ℕ → ℕ),
      (∀ a n, 0 < σ a n) ∧
      (∀ a, IsLUB (range fun n => D n / σ a n) 1) ∧
      (∀ a n : ℕ, σ a (n + 1) / σ a n ∈ Icc (exp (-(1 / (a + 1)))) 1) ∧
      (∀ n, Tendsto (fun a => σ a n) atTop atTop) ∧
      Tendsto i atTop atTop ∧ Tendsto (fun a => D (i a) / σ a (i a)) atTop (𝓝 1) := by
  obtain ⟨M, h⟩ := bd
  have b n : D n ≤ M := h (mem_range_self n)
  choose σ i pos one rate small esc near using fun a =>
    majorant ((nn 0).trans (b 0)) b slow a (show 0 < 1 / (a + 1 : ℝ) by positivity)
  refine ⟨σ, i, pos, one, rate, ?_, tendsto_atTop_mono esc tendsto_id, ?_⟩
  · intro n
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    exact (eventually_ge_atTop n).mono fun a ha => small a n ha
  · have t := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
    rw [sub_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
      (fun a => (near a).1) (fun a => (near a).2)


open ReturningProfiles

theorem near_max (nn : ∀ n, 0 < D n) (bd : BddAbove (range D))
    (slow : ¬ Decays D) (lag : ℕ) :
    ∃ n μ, (∀ j, D j ≤ μ j) ∧ Antitone μ ∧ (∀ j, μ j / 2 ≤ μ (j+1)) ∧
      μ n < 2 * D (n + lag) := by
  obtain ⟨σ, j, pos, sup, rate, -, late, near⟩ :=
    slowly_varying (fun n => (nn n).le) bd (by
      rintro ⟨C, γ, g, h⟩
      exact slow ⟨γ, g, C, by simpa using (nn 0).trans_le (h 0), Eventually.of_forall h⟩)
  have rt := tendsto_one_div_add_atTop_nhds_zero_nat.neg.rexp
  rw [neg_zero, exp_zero] at rt
  have t := (rt.pow lag).mul near
  rw [one_pow, one_mul] at t
  have ev := lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨a, hj, high, step⟩ :=
    ((late.eventually (eventually_ge_atTop lag)).and
      ((t.eventually ev).and (rt.eventually ev))).exists
  let r := exp (-(1 / (a + 1 : ℝ)))
  change 1 / 2 < r ^ lag * (D (j a) / σ a (j a)) at high
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hj
  rw [← mul_div_assoc, div_lt_div_iff₀ (by norm_num) (pos ..), hn] at high
  have lower k : r ^ k * σ a n ≤ σ a (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
        ((le_div_iff₀ (pos ..)).mp (rate a _).1)
  have mono : Antitone (σ a) :=
    antitone_nat_of_succ_le fun i => (div_le_one (pos ..)).mp (rate a i).2
  refine ⟨n, σ a, (fun i => (div_le_one (pos ..)).mp ((sup a).1 (mem_range_self _))),
    mono, ?_, ?_⟩
  · intro i
    rw [← one_div_mul_eq_div]
    exact (le_div_iff₀ (pos ..)).mp ((le_of_lt step).trans (rate a i).1)
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ r ^ lag by unfold r; positivity)
    linarith only [high, lower lag]

/-- Paid on a suffix; at the next larger price, paid even from one
index earlier; and so on through price one. -/
public inductive Ramp (P : ℕ → ℝ → Prop) : ℕ → ℝ → Prop where
  | start {n} (paid : ∀ b, P (n + b) 1) : Ramp P n 1
  | next {n s} (paid : ∀ b, P (n + 1 + b) (s / 2)) (prev : Ramp P n s) :
      Ramp P (n + 1) (s / 2)

public theorem Ramp.top {P n s} (h : Ramp P n s) : P n s := by
  cases h with
  | start paid => exact paid 0
  | next paid => exact paid 0

/-- Paper V §10, suffix version. Slot tests at each index, to be paid
at decreasing prices (dyadic, matching the factor of improvement).

Suppose, whenever the tests are paid on such a ramp, we can strictly
improve (by factor two) at slot `lag` into that suffix.
Then we can pay all tests at prices that decay exponentially.

We explicitly include a floor as part of the price requirement, both for
first failures to exist and to facilitate the improvement: in dealing with
the extreme tails of the velocity differences we *want* a floor,
as in §10.5 for geometric errors from early fields.
-/
public theorem normalize (P : ℕ → ℝ → Prop) (lag : ℕ)
    (floor : ∀ n s, P n s → 1 / (2 : ℝ) ^ n ≤ s)
    (start : ∀ n, P n 1)
    (improve : ∀ n s, Ramp P n s →
      P (n + lag) (s / 2)) :
    ∃ d, Decays d ∧ ∀ n, P n (d n) := by
  classical
  let price (k : ℕ) := 1 / (2 : ℝ) ^ k
  have dec : StrictAnti price :=
    fun _ _ h => one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
  have half k : price k / 2 = price (k + 1) := by unfold price; rw [div_div, ← pow_succ]

  -- Dyadic discrepancy: price just before first failing price.
  have bad n : ∃ k, ¬ P n (price (k + 1)) :=
    ⟨n, fun p => (dec (Nat.lt_succ_self n)).not_ge (floor _ _ p)⟩
  let K n := Nat.find (bad n)
  let D n := price (K n)
  have unit n : D n ∈ Ioc (0 : ℝ) 1 := ⟨one_div_pos.mpr (by positivity),
    div_le_self zero_le_one (one_le_pow₀ (by norm_num))⟩
  have paid n k (h : D n < 2 * price k) : P n (price k) := by
    cases k with
    | zero => simpa only [price, pow_zero, div_one] using start n
    | succ k =>
      rw [← half, mul_div_cancel₀ _ two_ne_zero] at h
      exact not_not.mp (Nat.find_min (bad n) (dec.lt_iff_gt.mp h))
  refine ⟨D, ?_, fun n => paid n _ (by rw [two_mul]; exact lt_add_of_pos_right _ (unit n).1)⟩
  by_contra slow
  have bd : BddAbove (range D) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (unit n).2⟩
  obtain ⟨n, μ, dom, mono, step, high⟩ := near_max (fun n => (unit n).1) bd slow lag
  -- Use D at the nearly maximizing index as our common divisor.
  apply Nat.find_spec (bad (n + lag))
  rw [← half]
  apply improve
  suffices ∀ k j, μ j < 2 * price k → Ramp P j (price k) from this _ n high
  intro k
  induction k with
  | zero => intro j _; rw [show price 0 = 1 by unfold price; simp]; exact .start fun _ => start _
  | succ k ih =>
    intro j hj
    have pay b := paid (j + b) (k+1) ((dom _).trans_lt ((mono (Nat.le_add_right ..)).trans_lt hj))
    cases j with
    | zero => exact (dec (Nat.zero_lt_succ k)).not_ge (floor _ _ (pay 0)) |>.elim
    | succ i =>
      rw [← half]
      refine .next (fun b => by rw [half]; exact pay b) (ih _ ?_)
      rw [← half] at hj
      linarith only [step i, hj]

/-! ## Interpolation on the extended segment -/

theorem optimize {M B A : ℝ} (m : 0 ≤ M) (b : 0 ≤ B) (a : 0 ≤ A)
    (bound : ∀ h ∈ Icc (0 : ℝ) (1 / 8), h * A ≤ 2 * M + B * h * h) :
    A ≤ 32 * (M + √(M * B)) := by
  rcases le_or_gt (B / 4) A with high | low
  · linarith only [high, bound _ (right_mem_Icc.mpr (by norm_num)), sqrt_nonneg (M * B)]
  have pos : 0 < 2 * B := by linarith only [low, a]
  let h := A / (2 * B)
  have ok := bound h ⟨div_nonneg a pos.le, (div_le_iff₀ pos).mpr (by linarith only [low])⟩
  have eq : h * (2 * B) = A := div_mul_cancel₀ _ pos.ne'
  have sq : A ^ 2 ≤ 8 * M * B := by
    rw [← eq] at ok ⊢
    linear_combination 4 * B * ok
  apply le_trans (b := 32 * √(M * B)) _ (by linarith only [m])
  rw [← sq_le_sq₀ a (by positivity), mul_pow, sq_sqrt (by positivity)]
  linarith only [sq, mul_nonneg m b]

/-- Paper V Lemma 11.2, for twice differentiable functions on the
extended segment (one-sided derivatives at the ends). -/
public theorem interpolation {σ B : ℝ} (pos : 0 < σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f f₁ f₂ : ℝ → E) :
    let J := Icc (-(1 / 8) : ℝ) (σ + 1 / 8)
    (∀ x ∈ J, HasDerivWithinAt f (f₁ x) J x) →
    (∀ x ∈ J, HasDerivWithinAt f₁ (f₂ x) J x) →
    (∀ x ∈ J, ‖f x‖ ≤ M) → (∀ x ∈ J, ‖f₂ x‖ ≤ B) →
    (⨆ s : Icc 0 σ, ‖f₁ s‖) ∈ Icc (‖f σ - f 0‖ / σ) (32 * (M + √(M * B))) := by
  intro J d d' m b
  have sub : Icc 0 σ ⊆ J := Icc_subset_Icc (by norm_num) (le_add_of_nonneg_right (by norm_num))
  have cap (s) (hs : s ∈ Icc 0 σ) : ‖f₁ s‖ ≤ 32 * (M + √(M * B)) := by
    have nn := (norm_nonneg _).trans (b s (sub hs))
    apply optimize ((norm_nonneg _).trans (m s (sub hs))) nn (norm_nonneg _)
    intro h hh
    have incl : Icc s (s + h) ⊆ J := Icc_subset_Icc (sub hs).1 (add_le_add hs.2 hh.2)
    have mv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (d' x (incl hx)).mono incl)
      (fun x hx => b x (incl (Ico_subset_Icc_self hx)))
    let g x := f x - (x - s) • f₁ s
    have gd (x) (hx : x ∈ Icc s (s + h)) :
        HasDerivWithinAt g (f₁ x - f₁ s) (Icc s (s + h)) x := by
      apply HasDerivWithinAt.sub ((d x (incl hx)).mono incl)
      simpa only [one_smul, id_eq] using ((hasDerivWithinAt_id x _).sub_const s).smul_const (f₁ s)
    have rh : s + h ∈ Icc s (s + h) := ⟨le_add_of_nonneg_right hh.1, le_rfl⟩
    have rem := norm_image_sub_le_of_norm_deriv_le_segment' gd (C := B * h)
      (fun x hx => (mv x (Ico_subset_Icc_self hx)).trans
        (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hx.2.le) nn)) _ rh
    have diff := norm_sub_le_of_le (m _ (incl rh)) (m _ (sub hs))
    have pay := norm_sub_le_of_le diff rem
    have eq : f (s + h) - f s - (g (s + h) - g s) = h • f₁ s := by
      simp only [g, sub_self, zero_smul, add_sub_cancel_left]
      abel
    rwa [eq, norm_smul, Real.norm_of_nonneg hh.1, ← two_mul, add_sub_cancel_left] at pay
  have bdd : BddAbove (range fun s : Icc 0 σ => ‖f₁ s‖) := by
    use 32 * (M + √(M * B))
    rintro _ ⟨s, rfl⟩
    exact cap s s.property
  have last := right_mem_Icc.mpr pos.le
  have : Nonempty (Icc 0 σ) := ⟨σ, last⟩
  refine ⟨(div_le_iff₀ pos).mpr ?_, ciSup_le fun s => cap s s.property⟩
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (d x (sub hx)).mono sub)
    (fun x hx => le_ciSup bdd ⟨x, Ico_subset_Icc_self hx⟩) _ last

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
