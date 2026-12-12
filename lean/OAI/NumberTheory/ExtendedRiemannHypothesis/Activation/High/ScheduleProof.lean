module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate

/-!
# Scheduling the three stages

We use surplus `8 * log m` in both the first and the third stages. In the second
stage we only have `ε * log m` for a fixed (possibly tiny) `ε>0` (from a pool of `≥ c * log m`
centers), but that still lets us add `⌈A * log m⌉` new centers for `A` arbitrarily
large and fixed. In the last stage we use `m³` centers.

See `Seed` for the first stage and `Propagate` for each subsequent step.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

private lemma eventually_log (D : ℝ) :
    ∀ᶠ s in Scale.large q P, D * log s.m ≤ s.b := by
  have ev := (isLittleO_log_id_atTop.const_mul_left (D * P.J)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq, Nat.cast_pow, log_pow, ← mul_assoc]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs

private lemma eventually_height_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * √z + 2 ≤ ε * z := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_sqrt_atTop.const_mul_atTop hε).eventually
    (eventually_ge_atTop (C + 2))] with z hz he
  calc
    _ ≤ (C + 2) * √z := by linarith [one_le_sqrt.mpr hz]
    _ ≤ ε * √z * √z := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans hz)]

private lemma decay {m : ℝ} (hm : 16 ≤ m) :
    m ^ 3 * exp (-(8 * log m) / 2) ≤ 1 / 16 := by
  have hp : 0 < m := by linarith
  rw [show -(8 * log m) / 2 = -(↑(4 : ℕ) * log m) by push_cast; ring]
  rw [exp_neg, exp_nat_mul, exp_log hp]
  field_simp
  exact hm

private lemma eventually_middle_cost {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, (⌈A * z⌉₊ : ℝ) * (9 * exp (-(ε * z) / 2)) ≤ 1 := by
  have ev : Tendsto (fun x => 18 * (A + 1) / ε * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (18 * (A + 1) / ε)
  have tg : Tendsto (fun z => ε * z / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hε).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (ev.comp tg).eventually (ge_mem_nhds one_pos)] with z hz h
  have hzpos := one_pos.trans_le hz
  calc
    _ ≤ ((A + 1) * z) * (9 * exp (-(ε * z) / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.ceil_lt_add_one (mul_pos hA hzpos).le]
    _ = 18 * (A + 1) / ε * ((ε * z / 2) * exp (-(ε * z / 2))) := by rw [neg_div]; field_simp; ring
    _ ≤ _ := h

private lemma tendsto_log : Tendsto (fun s => log s.m) (Scale.large q P) atTop :=
  tendsto_log_atTop.comp Scale.tendsto_m_real

private lemma eventually_first (C : ℝ) :
    ∀ᶠ s in Scale.large q P,
      2 ≤ 8 * log s.m ∧
      C * √(log s.m) + 8 * log s.m ≤ s.b ∧
      8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2 := by
  filter_upwards [tendsto_log.eventually (eventually_ge_atTop 1),
    tendsto_log.eventually (eventually_height_error C one_pos), eventually_log 9,
    eventually_log (P.c⁻¹), Scale.tendsto_m_real.eventually (eventually_ge_atTop 16)]
    with s hl he h9 hc hm
  refine ⟨by linarith, by linarith, ?_⟩
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have hcard := s.regH.card_le.trans (hc.trans hb)
  calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by linarith only [decay hm]

private lemma eventually_middle (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, ∃ (gain : ℝ) (n : ℕ),
      2 ≤ gain ∧
      C * √(log s.m) + gain + 2 ≤ (radius P).inner * (P.c * log s.m) / d ∧
      (n : ℝ) * (9 * exp (-gain / 2)) ≤ 1 ∧
      C * √(log s.m) + 8 * log s.m + 2 ≤ (radius P).inner * n / d := by
  let ε := (radius P).inner * P.c / d / 2
  let A := 9 * d / (radius P).inner
  have hr := (radius P).inner_pos
  have hc := P.c_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by unfold ε; positivity
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [tendsto_log.eventually (eventually_height_error C hε),
    tendsto_log.eventually (eventually_height_error C one_pos),
    (tendsto_log.const_mul_atTop hε).eventually (eventually_ge_atTop 2),
    tendsto_log.eventually (eventually_middle_cost hA hε)] with s he he' hg hm
  refine ⟨_, _, hg, ?_, hm, ?_⟩
  · calc
      _ ≤ 2 * (ε * log s.m) := by linarith only [he]
      _ = _ := by unfold ε; ring
  · calc
      _ ≤ 9 * log s.m := by linarith only [he']
      _ = (radius P).inner * (A * log s.m) / d := by unfold A; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

private lemma eventually_last :
    ∀ᶠ s in Scale.large q P,
      (s.m : ℝ) ^ 3 * (9 * exp (-(8 * log s.m) / 2)) ≤ 1 ∧
      2 * (s.m : ℝ) ^ 2 / (s.m : ℝ) ^ 3 ≤ (radius P).inner := by
  filter_upwards [Scale.tendsto_m_real.eventually (eventually_ge_atTop 16),
    (Scale.tendsto_m_real.const_mul_atTop (radius P).inner_pos).eventually
      (eventually_ge_atTop 2)] with s hm hr
  constructor
  · linarith only [decay hm]
  · have hm' : 0 < (s.m : ℝ) := by linarith
    field_simp
    linarith only [hr]

/-- For every sufficiently large scale: the prime excess and two density
lower bounds suffice to schedule the high sensor batches. For any cost
satisfying the step hypothesis, obtain coverage at cost increment at most 3. -/
public theorem eventually_schedules (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, Schedules s d C := by
  filter_upwards [eventually_first C, eventually_middle C hd, eventually_last]
    with s h1 h2 h3
  intro wa wb ha hb hex cost hstep ell hell hlog
  -- Stage 1, with surplus 8 log m.
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    seed s hstep hex h1.1 h1.2.1 h1.2.2
  -- Stage 2, with possibly smaller logarithmic surplus. Choose enough centers
  -- to bootstrap again to a surplus of 8 log m in Stage 3.
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h2
  have hr := (radius P).inner_pos
  have expand2 := hp1.propagate s hcap hd ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have hc2' := hc2.trans (add_le_add hc1 cheap)
  -- Stage 3. Centers can drift arbitrarily far to the left;
  -- they target the points of a grid modulo log ell.
  have expand3 := hp2.propagate s hcap hd ha hb hstep Stage.second_canBack h1.1
    (by rwa [hn2])
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow]
    exact le_trans (by gcongr) h3.2
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos 3) mesh
  rw [Nat.cast_pow] at hc3
  refine ⟨hist3, cov, hc3.trans ?_⟩
  exact (add_le_add hc2' h3.1).trans (by linarith only)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
