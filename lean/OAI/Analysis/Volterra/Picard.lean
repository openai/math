module
public import OAI.Analysis.Volterra.Duhamel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-! # Picard iteration

The majorant for differences is `A * (t-s)^p` with `A = M * L`.
In the sup norm weighted by the reciprocal of `gain A p (t-a)`,
the integral operator is a half-contraction. This gives stability and
geometric convergence of Picard iterates whenever they stay in a fixed ball.
We apply it on invariant balls and also near approximate solutions
(small residual). Applications here: persistence under L¹-small
perturbations; holomorphic dependence via Picard iteration.
-/

open OAI.Analysis.Analytic.BanachSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section

open scoped NormEstimates.FastNormed
open Set _root_.MeasureTheory Filter Topology

namespace Volterra

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable {a b t B C L M p ε : ℝ}
variable {N : ℝ → X → Y} {u v w : ℝ → X}

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] {K : ℝ → ℝ → Y →L[ℝ] X}

variable {A D : ℝ}

/-! ## Exponential weight and singular Gronwall estimate -/

/-- Exponential rate for contraction and stability. -/
def rate (A p : ℝ) : ℝ := (1 + 2 * A * Real.Gamma (p + 1)) ^ ((p + 1)⁻¹)

/-- Uniform stability factor. -/
def gain (A p d : ℝ) : ℝ := 2 * Real.exp (rate A p * d)

theorem rate_pos (hA : 0 ≤ A) (hp : -1 < p) : 0 < rate A p := by
  have hp' := neg_lt_iff_pos_add.mp hp
  unfold rate
  positivity

theorem gain_pos (A p d) : 0 < gain A p d := by unfold gain; positivity

theorem gain_mono (hA : 0 ≤ A) (hp : -1 < p) : Monotone (gain A p) := by
  intro x y h
  unfold gain
  have := rate_pos hA hp
  gcongr

theorem gain_ge_two (hA : 0 ≤ A) (hp : -1 < p) (hat : a ≤ t) : 2 ≤ gain A p (t - a) := by
  calc 2 = gain A p 0 := by simp [gain]
       _ ≤ _ := gain_mono hA hp (sub_nonneg.mpr hat)

private theorem gain_half (hA : 0 ≤ A) (hp : -1 < p) (hat : a ≤ t)
    (hC : 0 ≤ C) : C ≤ gain A p (t - a) * C / 2 := by
  rw [le_div_iff₀ (by norm_num), mul_comm C]
  exact mul_le_mul_of_nonneg_right (gain_ge_two hA hp hat) hC

private theorem laplace_le_half (hA : 0 ≤ A) (hp : -1 < p) (ht : 0 ≤ t) :
    A * (∫ s in 0..t, s ^ p * Real.exp (-(rate A p * s))) ≤ 1 / 2 := by
  have hp' := neg_lt_iff_pos_add.mp hp
  have hr := rate_pos hA hp
  have hd : 0 < 1 + 2 * A * Real.Gamma (p + 1) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hp' hr
  rw [add_sub_cancel_right, one_div, Real.inv_rpow hr.le,
    show rate A p ^ (p + 1) = _ from Real.rpow_inv_rpow hd.le hp'.ne'] at h
  rw [intervalIntegral.integral_of_le ht]
  calc
    _ ≤ A * ∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-(rate A p * s)) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ ?_ ?_) hA
      · by_contra hbad
        rw [integral_undef hbad] at h
        exact h.symm.not_gt (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
      · exact Eventually.of_forall fun _ hs => hs.1
    _ ≤ _ := by
      rw [h, ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ hd]
      linarith

theorem integral_gain_le (hA : 0 ≤ A) (hp : -1 < p) (hat : a ≤ t) (hD : 0 ≤ D) :
    ∫ s in a..t, A * (t - s) ^ p * (gain A p (s - a) * D) ≤
      gain A p (t - a) * D / 2 := by
  calc
    _ = (A * ∫ s in a..t, (t - s) ^ p * Real.exp (-(rate A p * (t - s)))) *
          (gain A p (t - a) * D) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [gain]
      rw [show rate A p * (s - a) = -(rate A p * (t - s)) + rate A p * (t - a) by ring,
        Real.exp_add]
      ring
    _ ≤ (1 / 2) * (gain A p (t - a) * D) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun x => x ^ p * Real.exp (-(rate A p * x))) t, sub_self]
      exact mul_le_mul_of_nonneg_right (laplace_le_half hA hp (sub_nonneg.mpr hat))
        (mul_nonneg (gain_pos ..).le hD)
    _ = _ := by ring

private theorem integrable_gain (hp : -1 < p) (A a t D) :
    IntervalIntegrable (fun s => A * (t - s) ^ p * (gain A p (s - a) * D)) volume a t := by
  apply (majorant_integrable hp ..).mul_continuousOn
  unfold gain
  fun_prop

/-- Gronwall-like estimate via a contraction property. -/
theorem gronwall_of_half (hA : 0 ≤ A) (hp : -1 < p)
    (hC : 0 ≤ C) {g : ℝ → ℝ} (hb : ∃ B, ∀ t ∈ Icc a b, g t ≤ B)
    (h : ∀ D, 0 ≤ D → (∀ s ∈ Icc a b, g s ≤ gain A p (s - a) * D) →
      ∀ t ∈ Icc a b, g t ≤ C + gain A p (t - a) * D / 2) :
    ∀ t ∈ Icc a b, g t ≤ gain A p (t - a) * C := by
  let S := {D | 0 ≤ D ∧ ∀ s ∈ Icc a b, g s ≤ gain A p (s - a) * D}
  let D := sInf S
  have hs : S.Nonempty := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨max B 0, le_max_right .., fun s hs => (hB s hs).trans ((le_max_left B 0).trans ?_)⟩
    exact le_mul_of_one_le_left (le_max_right ..) (one_le_two.trans (gain_ge_two hA hp hs.1))
  have hD : D ∈ S := by
    refine ⟨le_csInf hs (fun _ hx => hx.1), fun s hs' => ?_⟩
    rw [← div_le_iff₀' (gain_pos ..)]
    exact le_csInf hs fun _ hx => (div_le_iff₀' (gain_pos ..)).mpr (hx.2 s hs')
  have : D ≤ (C + D) / 2 := by
    refine csInf_le (s := S) ⟨0, fun _ hx => hx.1⟩
      ⟨div_nonneg (add_nonneg hC hD.1) zero_le_two, ?_⟩
    intro t ht
    refine (h D hD.1 hD.2 t ht).trans ?_
    rw [← mul_div_assoc, mul_add, add_div]
    exact add_le_add_left (gain_half hA hp ht.1 hC) _
  intro t ht
  exact (hD.2 t ht).trans (mul_le_mul_of_nonneg_left (by linarith) (gain_pos ..).le)

/-- Gronwall estimate at the endpoint. -/
theorem gronwall_growth (hA : 0 ≤ A) (hp : -1 < p) {J : ℝ → ℝ → X}
    (hb : ∃ B, Bound a b B u) (hv : Bound a b C v)
    (hu : ∀ t ∈ Icc a b, u t = v t + ∫ s in a..t, J t s)
    (hJ : ∀ t ∈ Icc a b, ∀ s ∈ Ioo a t, ‖J t s‖ ≤ A * (t - s) ^ p * (1 + ‖u s‖))
    {T} (ht : b ∈ Icc a T) :
    ‖u b‖ ≤ gain A p (T - a) * (1 + C) := by
  obtain ⟨B, hB⟩ := hb
  have hC := add_nonneg zero_le_one (hv.nonneg ht.1)
  calc
    _ ≤ 1 + ‖u b‖ := le_add_of_nonneg_left zero_le_one
    _ ≤ gain A p (b - a) * (1 + C) := by
      refine gronwall_of_half hA hp hC (g := fun t => 1 + ‖u t‖)
        ⟨1 + B, fun _ hs => add_le_add le_rfl (hB hs)⟩ ?_ b ⟨ht.1, le_rfl⟩
      intro D hD hd t ht
      rw [add_assoc, hu t ht]
      refine add_le_add le_rfl ((norm_add_le ..).trans (add_le_add (hv ht) ?_))
      refine le_trans (norm_integral_le_Ioo ht.1 (integrable_gain hp ..) ?_)
        (integral_gain_le hA hp ht.1 hD)
      exact fun s hs => (hJ t ht s hs).trans (mul_le_mul_of_nonneg_left
        (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (majorant_nonneg hA hs.2.le))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (gain_mono hA hp (sub_le_sub_right ht.2 a)) hC

/-! ## Contraction and uniqueness -/

private theorem KernelOn.half (hK : KernelOn a b M p K) (hN : NonlinBall a b B L N)
    (hBu : Bound a b B u) (hBw : Bound a b B w)
    (hD : 0 ≤ D) (hd : ∀ s ∈ Icc a b, ‖u s - w s‖ ≤ gain (M * L) p (s - a) * D)
    (ht : t ∈ Icc a b) {r : ℝ}
    (hr : ∀ m, IntervalIntegrable m volume a t →
      (∀ s ∈ Ioo a t, ‖K t s (N s (u s) - N s (w s))‖ ≤ m s) → r ≤ ∫ s in a..t, m s) :
    r ≤ gain (M * L) p (t - a) * D / 2 := by
  refine le_trans (hr _ (integrable_gain hK.order ..) ?_)
    (integral_gain_le (mul_nonneg hK.nonneg hN.nonneg) hK.order ht.1 hD)
  intro s hs
  have hsb : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  calc
    _ ≤ M * (t - s) ^ p * (L * (gain (M * L) p (s - a) * D)) :=
      hK.le hs.1.le hs.2 ht.2 <| (hN.lip hsb (hBu hsb) (hBw hsb)).trans
        (mul_le_mul_of_nonneg_left (hd s hsb) hN.nonneg)
    _ = _ := by ring


private theorem pic_bound
    (hiu : IntervalIntegrable (fun s => K t s (N s (u s))) volume a t)
    (hiw : IntervalIntegrable (fun s => K t s (N s (w s))) volume a t)
    (ht : a ≤ t) (m) (hi : IntervalIntegrable m volume a t)
    (h : ∀ s ∈ Ioo a t, ‖K t s (N s (u s) - N s (w s))‖ ≤ m s) :
    ‖pic a K N v u t - pic a K N v w t‖ ≤ ∫ s in a..t, m s := by
  rw [pic, pic, add_sub_add_left_eq_sub, duhamel, duhamel,
    ← intervalIntegral.integral_sub hiu hiw]
  exact norm_integral_le_Ioo ht hi (fun s hs => by rw [← map_sub]; exact h s hs)

/-- Half-contraction of Picard iteration, in an exponential weight. -/
theorem KernelOn.contract (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N)
    (hu : Traj a b u) (hBu : Bound a b B u) (hw : Traj a b w) (hBw : Bound a b B w)
    (hD : 0 ≤ D) (hd : ∀ s ∈ Icc a b, ‖u s - w s‖ ≤ gain (M * L) p (s - a) * D)
    (ht : t ∈ Icc a b) :
    ‖pic a K N v u t - pic a K N v w t‖ ≤ gain (M * L) p (t - a) * D / 2 :=
  hK.half hN hBu hBw hD hd ht
    (pic_bound (hK.integrable_ball hN hu hBu ht) (hK.integrable_ball hN hw hBw ht) ht.1)

/-- Uniqueness from just a norm inequality on differences. We test against
integrable majorants so the paths themselves needn't be measurable. -/
theorem KernelOn.eq_of_dominated (hK : KernelOn a b M p K) (hN : NonlinOn a b N)
    (hu : ∃ B, Bound a b B u) (hw : ∃ B, Bound a b B w)
    (h : ∀ t ∈ Icc a b, ∀ m, IntervalIntegrable m volume a t →
      (∀ s ∈ Ioo a t, ‖K t s (N s (u s) - N s (w s))‖ ≤ m s) →
      ‖u t - w t‖ ≤ ∫ s in a..t, m s) :
    EqOn u w (Icc a b) := by
  intro t ht
  obtain ⟨B, hu⟩ := hu
  obtain ⟨C, hw⟩ := hw
  obtain ⟨L, hL⟩ := hN (max B C) ((hu.nonneg (ht.1.trans ht.2)).trans (le_max_left ..))
  suffices ‖u t - w t‖ ≤ gain (M * L) p (t - a) * 0 by simpa [sub_eq_zero] using this
  refine gronwall_of_half (mul_nonneg hK.nonneg hL.nonneg) hK.order le_rfl
    (g := fun r => ‖u r - w r‖) ⟨_, fun _ hr => hu.sub hw hr⟩ ?_ t ht
  intro D hD hd r hr
  rw [zero_add]
  exact hK.half hL (hu.weaken (le_max_left ..)) (hw.weaken (le_max_right ..)) hD hd hr (h r hr)

theorem Solves.unique_of_integrable (hu : Solves a b K N v u) (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N)
    (hb : ∃ B, Bound a b B w)
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => K t s (N s (w s))) volume a t)
    (he : EqOn w (pic a K N v w) (Icc a b)) :
    EqOn u w (Icc a b) := by
  apply hK.eq_of_dominated hN hu.bdd hb
  intro t ht m him hm
  rw [hu.eqn ht, he ht]
  exact pic_bound (hK.integrable_nonlin hN hu.toTraj ht) (hi t ht) ht.1 m him hm

theorem Solves.unique (hu : Solves a b K N v u) (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hw : Solves a b K N v w) :
    EqOn u w (Icc a b) :=
  hu.unique_of_integrable hK hN hw.bdd (fun _ => hK.integrable_nonlin hN hw.toTraj) hw.eqn

omit [NormedSpace ℝ X] in
theorem Bound.swap (h : Bound a b B (u - v)) : Bound a b B (v - u) :=
  fun t ht => (norm_sub_rev (v t) (u t)).trans_le (h ht)

/-- Computing the residual of a solution with respect to perturbed parameters. -/
theorem Solves.residual (hu : Solves a b K N v u)
    {K' : ℝ → ℝ → Y →L[ℝ] X} {N' : ℝ → X → Y} {v' : ℝ → X}
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => K t s (N s (u s))) volume a t)
    (hi' : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => K' t s (N' s (u s))) volume a t)
    (hv : Bound a b A (v - v'))
    (h : Bound a b B (fun t => ∫ s in a..t, K t s (N s (u s)) - K' t s (N' s (u s)))) :
    Bound a b (A + B) (u - pic a K' N' v' u) := by
  refine (hv.add h).congr (fun t ht => ?_)
  rw [Pi.sub_apply, hu.eqn ht, pic, pic, add_sub_add_comm, duhamel, duhamel,
    ← intervalIntegral.integral_sub (hi t ht) (hi' t ht)]
  rfl

/-! ## Existence by Picard iteration -/

section Iteration

variable {x : ℕ → ℝ → X}

/-- Uniform Cauchy estimate: after `k` steps all differences have gained `k` halves. -/
private theorem KernelOn.pair (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N)
    (hx : ∀ n, Traj a b (x n) ∧ Bound a b B (x n))
    (hs : ∀ n, x (n + 1) = pic a K N v (x n)) (k : ℕ) :
    ∀ n m, k ≤ n → k ≤ m → ∀ t ∈ Icc a b,
      ‖x n t - x m t‖ ≤ gain (M * L) p (t - a) * (B * (1 / 2) ^ k) := by
  induction k with
  | zero =>
    intro n m _ _ t ht
    refine ((hx n).2.sub (hx m).2 ht).trans ?_
    rw [pow_zero, mul_one, ← two_mul]
    exact mul_le_mul_of_nonneg_right
      (gain_ge_two (mul_nonneg hK.nonneg hN.nonneg) hK.order ht.1)
      ((hx n).2.nonneg (ht.1.trans ht.2))
  | succ k ih =>
    intro n m h₁ h₂ t ht
    cases n with | zero => omega | succ n =>
    cases m with | zero => omega | succ m =>
    have hB := (hx n).2.nonneg (ht.1.trans ht.2)
    rw [hs n, hs m]
    exact (hK.contract hN (hx n).1 (hx n).2 (hx m).1 (hx m).2
      (by positivity) (ih n m (Nat.le_of_succ_le_succ h₁)
        (Nat.le_of_succ_le_succ h₂)) ht).trans_eq (by rw [pow_succ]; ring)

theorem tendsto_gain_tail (A p d B) :
    Tendsto (fun n : ℕ => gain A p d * (B * (1 / 2) ^ n)) atTop (𝓝 0) := by
  simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul B).const_mul (gain A p d))

/-- Bounded Picard iterates converge geometrically to a solution. -/
theorem KernelOn.exists_of_iterates [CompleteSpace X] (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N)
    (hx : ∀ n, Traj a b (x n) ∧ Bound a b B (x n))
    (hs : ∀ n, x (n + 1) = pic a K N v (x n)) :
    ∃ u, Solves a b K N v u ∧ Bound a b B u ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => x n t) atTop (𝓝 (u t)) := by
  let u t := atTop.limUnder (fun n => x n t)
  have lim (t) (ht : t ∈ Icc a b) : Tendsto (fun n => x n t) atTop (𝓝 (u t)) := by
    refine tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_tendsto_0 _ ?_ (tendsto_gain_tail (M * L) p (t - a) B)
    intro n m k hn hm
    rw [dist_eq_norm]
    exact hK.pair hN hx hs k n m hn hm t ht
  have hb : Bound a b B u :=
    fun t ht => le_of_tendsto (lim t ht).norm (Eventually.of_forall fun n => (hx n).2 ht)
  have tail (n) (t) (ht : t ∈ Icc a b) :
      ‖u t - x n t‖ ≤ gain (M * L) p (t - a) * (B * (1 / 2) ^ n) := by
    apply le_of_tendsto ((lim t ht).sub tendsto_const_nhds).norm
    filter_upwards [eventually_ge_atTop n] with m hm using hK.pair hN hx hs n m n hm le_rfl t ht
  -- Uniform convergence gives continuity
  have tail' (n) : Bound a b (gain (M * L) p (b - a) * (B * (1 / 2) ^ n)) (u - x n) := by
    intro t ht
    have := hb.nonneg (ht.1.trans ht.2)
    exact (tail n t ht).trans (mul_le_mul_of_nonneg_right
      (gain_mono (mul_nonneg hK.nonneg hN.nonneg) hK.order (sub_le_sub_right ht.2 a))
      (by positivity))
  have hc : ContinuousOn u (Ioc a b) := by
    refine TendstoUniformlyOn.continuousOn (p := atTop) ?_
      (Eventually.of_forall fun n => (hx n).1.cont).frequently
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_gain_tail (M * L) p (b - a) B).eventually
      (gt_mem_nhds hε)] with n hn t ht
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (tail' n (Ioc_subset_Icc_self ht)) hn
  -- Hence the contraction estimate applies against the limit; pass the identity
  have hu : Traj a b u := ⟨hc, _, hb⟩
  refine ⟨u, ⟨hu, ?_⟩, hb, lim⟩
  intro t ht
  have hlim : Tendsto (fun n => x (n + 1) t) atTop (𝓝 (u t)) :=
    (lim t ht).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hlim
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_gain_tail (M * L) p (t - a) B)
  intro n
  rw [hs, dist_comm, dist_eq_norm]
  have := hb.nonneg (ht.1.trans ht.2)
  refine (hK.contract hN hu hb (hx n).1 (hx n).2 (by positivity) (tail n) ht).trans ?_
  exact half_le_self (mul_nonneg (gain_pos ..).le (by positivity))

end Iteration

variable [CompleteSpace X]

/-- Persistence near an approximate solution. -/
theorem KernelOn.exists_near (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N) (hv : Traj a b v)
    (hw : Traj a b w) (hC : Bound a b C w)
    (hr : Bound a b ε (pic a K N v w - w))
    (h : C + gain (M * L) p (b - a) * ε ≤ B) :
    let x n := (pic a K N v)^[n] w
    (∀ n, Traj a b (x n) ∧ Bound a b B (x n)) ∧
    ∃ u, Solves a b K N v u ∧ Bound a b B u ∧
      Bound a b (gain (M * L) p (b - a) * ε) (u - w) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => x n t) atTop (𝓝 (u t)) := by
  intro x
  have hs (n) : x (n + 1) = pic a K N v (x n) := Function.iterate_succ_apply' ..
  -- Picard iteration preserves the tube about w.
  let Near (y : ℝ → X) :=
    ∀ t ∈ Icc a b, ‖y t - w t‖ ≤ gain (M * L) p (t - a) * ε
  have hA := mul_nonneg hK.nonneg hN.nonneg
  have close {y} (hy : Near y) : Bound a b (gain (M * L) p (b - a) * ε) (y - w) :=
    fun t ht => (hy t ht).trans (mul_le_mul_of_nonneg_right
      (gain_mono hA hK.order (sub_le_sub_right ht.2 a)) (hr.nonneg (ht.1.trans ht.2)))
  have bound {y} (hy : Near y) : Bound a b B y := by
    simpa using (hC.add (close hy)).weaken h
  have h0 : Near w := by
    intro t ht
    rw [sub_self, norm_zero]
    exact mul_nonneg (gain_pos ..).le (hr.nonneg (ht.1.trans ht.2))
  have step (n) : Traj a b (x n) ∧ Near (x n) := by
    induction n with
    | zero => exact ⟨hw, h0⟩
    | succ n ih =>
      rw [hs]
      refine ⟨hK.traj_pic_ball hN hv ih.1 (bound ih.2), ?_⟩
      intro t ht
      have hε := hr.nonneg (ht.1.trans ht.2)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (pic a K N v w t) _).trans ?_
      exact (add_le_add (hK.contract hN ih.1 (bound ih.2) hw (bound h0) hε ih.2 ht)
        ((hr ht).trans (gain_half hA hK.order ht.1 hε))).trans_eq (add_halves _)
  have hx (n) : Traj a b (x n) ∧ Bound a b B (x n) := ⟨(step n).1, bound (step n).2⟩
  obtain ⟨u, hu, hb, lim⟩ := hK.exists_of_iterates hN hx hs
  refine ⟨hx, u, hu, hb, fun t ht => ?_, lim⟩
  exact le_of_tendsto ((lim t ht).sub tendsto_const_nhds).norm
    (Eventually.of_forall fun n => close (step n).2 ht)

/-- Existence by an invariant ball. (Contraction is in a weaker weighted sup norm.) -/
theorem KernelOn.exists_ball (hK : KernelOn a b M p K)
    (hN : NonlinBall a b B L N) (hv : Traj a b v) (hB : 0 ≤ B)
    (h : ∀ u, Bound a b B u → Bound a b B (pic a K N v u)) :
    ∃ u, Solves a b K N v u ∧ Bound a b B u := by
  let x (n : ℕ) := (pic a K N v)^[n] (fun _ => 0)
  have hs (n) : x (n + 1) = pic a K N v (x n) := Function.iterate_succ_apply' ..
  have hx (n) : Traj a b (x n) ∧ Bound a b B (x n) := by
    induction n with
    | zero => exact ⟨traj_const _, bound_const (x := 0) (by simpa using hB)⟩
    | succ n ih =>
      rw [hs]
      exact ⟨hK.traj_pic_ball hN hv ih.1 ih.2, h _ ih.2⟩
  obtain ⟨u, hu, hb, -⟩ := hK.exists_of_iterates hN hx hs
  exact ⟨u, hu, hb⟩

end

/-! ## L¹-small perturbations

To exploit small L¹ mass in the residual test, dominate the singularity
by a constant plus a small multiple of a worse integrable singularity.
-/

section

private theorem cap {p q η : ℝ} (hp : p ≤ 0) (hq : q < p) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ^ p ≤ η * s ^ q + C := by
  let r := η ^ ((p - q)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hη _
  have hqp : 0 < p - q := sub_pos.mpr hq
  refine ⟨r ^ p, by positivity, fun s hs => ?_⟩
  rcases le_total s r with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hs q), ← Real.rpow_sub hs]
    exact (Real.rpow_le_rpow hs.le h hqp.le).trans_eq
      (Real.rpow_inv_rpow hη.le hqp.ne')
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_nonpos hr h hp)

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]
variable {a b M p ε : ℝ}
variable {K : ℝ → ℝ → Y →L[ℝ] X}

private theorem exists_small_mul (hε : 0 < ε) (C : ℝ) : ∃ δ > (0 : ℝ), C * δ ≤ ε :=
  ⟨ε / max 1 C, by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hε.le⟩

theorem KernelOn.small_duhamel (h : KernelOn a b M p K) (hp : p ≤ 0) (hε : 0 < ε) (R : ℝ) :
    ∃ δ > 0, ∀ {f}, Bound a b R f → IntervalIntegrable f volume a b →
      (∫ t in a..b, ‖f t‖) ≤ δ → Bound a b ε (duhamel a K f) := by
  obtain ⟨q, hq, hqp⟩ := exists_between h.order
  obtain ⟨η, hη, hs⟩ := exists_small_mul (half_pos hε) (cost M q (b - a) * R)
  obtain ⟨C, hC, hc⟩ := cap hp hqp hη
  obtain ⟨δ, hδ, hd⟩ := exists_small_mul (half_pos hε) (M * C)
  refine ⟨δ, hδ, ?_⟩
  intro f hb hi hl t ht
  have hab := ht.1.trans ht.2
  have hR := hb.nonneg hab
  have hM := h.nonneg
  have i₁ := ((majorant_integrable hq M a t t).mul_const R).mul_const η
  have i₂ := (hi.norm.mono_set (show uIcc a t ⊆ uIcc a b by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2)).const_mul (M * C)
  refine (norm_integral_le_Ioo ht.1 (i₁.add i₂) ?_).trans ?_
  · intro s hst
    have hpos := sub_pos.mpr hst.2
    have hf := hb (t := s) ⟨hst.1.le, hst.2.le.trans ht.2⟩
    calc
      _ ≤ M * (t - s) ^ p * ‖f s‖ := h.le hst.1.le hst.2 ht.2 le_rfl
      _ ≤ M * (η * (t - s) ^ q + C) * ‖f s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _ hpos) hM) (norm_nonneg _)
      _ = M * (t - s) ^ q * ‖f s‖ * η + M * C * ‖f s‖ := by ring
      _ ≤ M * (t - s) ^ q * R * η + M * C * ‖f s‖ :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf (majorant_nonneg hM hst.2.le)) hη.le) le_rfl
  · rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_majorant hq,
      intervalIntegral.integral_const_mul]
    refine (add_le_add (le_trans ?_ hs) (le_trans ?_ hd)).trans_eq (add_halves ε)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR) hη.le
      exact cost_mono hM hq (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a)
    · exact mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval
        le_rfl ht.1 ht.2 (Eventually.of_forall fun _ => norm_nonneg _) hi.norm).trans hl)
        (by positivity)

/-- Persistence under perturbation of free term (uniformly small) and
nonlinearity (bounded, L¹-small along the solution, with uniform local estimates). -/
theorem KernelOn.persistence [CompleteSpace X] (h : KernelOn a b M p K)
    (hab : a ≤ b) (hp : p ≤ 0) (hε : 0 < ε) (R L L' : ℝ) :
    ∃ δ > 0, ∀ {N v u}, Solves a b K N v u → Bound a b R u → NonlinBall a b (R + ε) L N →
      ∀ {N' v'}, NonlinBall a b (R + ε) L' N' → Traj a b v' →
      Bound a b δ (v' - v) → (∫ t in a..b, ‖N' t (u t) - N t (u t)‖) ≤ δ →
      ∃ u', Solves a b K N' v' u' ∧ Bound a b ε (u' - u) := by
  obtain ⟨η, hη, hg⟩ := exists_small_mul hε (gain (M * L') p (b - a))
  obtain ⟨δ, hδ, hd⟩ := h.small_duhamel hp (half_pos hη)
    (L * (R + ε) + L + (L' * (R + ε) + L'))
  refine ⟨min δ (η / 2), by positivity, ?_⟩
  intro N v u hu hR hN N' v' hN' hv' hv hl
  have hb := hR.weaken (le_add_of_nonneg_right hε.le)
  have hb' := (hN.bound_comp hb).sub (hN'.bound_comp hb)
  let f t := N t (u t) - N' t (u t)
  have hi : IntervalIntegrable f volume a b := by
    have hm := hu.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact IntegrableOn.of_bound (measure_Icc_lt_top)
      ((hN.meas_comp hm hb).sub (hN'.meas_comp hm hb))
      _ ((ae_restrict_mem measurableSet_Icc).mono (fun _ ht => hb' ht))
  simp_rw [norm_sub_rev (N' _ _)] at hl
  have hd' : Bound a b (η / 2) (duhamel a K f) :=
    hd hb' hi (hl.trans (min_le_left ..))
  have hr : Bound a b η (u - pic a K N' v' u) := by
    refine (hu.residual
      (fun _ => h.integrable_ball hN hu.toTraj hb)
      (fun _ => h.integrable_ball hN' hu.toTraj hb)
      (hv.swap.weaken (min_le_right ..)) ?_).weaken (add_halves η).le
    simp_rw [← map_sub]
    exact hd'
  obtain ⟨-, u', hu', -, he, -⟩ := h.exists_near hN' hv' hu.toTraj hR hr.swap (add_le_add le_rfl hg)
  exact ⟨u', hu', he.weaken hg⟩

end

/-! ## Holomorphic dependence

We prove holomorphic dependence on parameters via Picard iteration.
Near a given parameter, use the base solution as the zeroth iterate. The residual
is uniformly small by Schwarz's lemma. This guarantees geometric convergence
with uniform estimates; and the iterates are holomorphic by dominated integration.
-/

open Metric
open scoped ContDiff

variable {X Y P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {a b M p C : ℝ}
variable {K : P → ℝ → ℝ → Y →L[ℝ] X} {N : P → ℝ → X → Y} {v u : P → ℝ → X}
variable {S : Set P}

/-- Holomorphic dependence for a solution selector: given existence at a basepoint,
solutions persist in a neighborhood, with uniform bounds and differentiability. -/
theorem smooth_selector
    (hS : IsOpen S)
    (hK : ∀ z ∈ S, KernelOn a b M p (K z))
    (hN : ∀ B, 0 ≤ B → ∃ L, ∀ z ∈ S, NonlinBall a b B L (N z))
    (hv : ∀ z ∈ S, Traj a b (v z)) (hC : ∀ z ∈ S, Bound a b C (v z))
    (hd : ∀ t s, a ≤ s → s < t → t ≤ b →
      DifferentiableOn ℂ (fun q : P × X => K q.1 t s (N q.1 s q.2)) (S ×ˢ univ))
    (hdv : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => v z t) S)
    (hselect : ∀ z ∈ S, (∃ y, Solves a b (K z) (N z) (v z) y) →
      Solves a b (K z) (N z) (v z) (u z))
    {z : P} (hz : z ∈ S) (hu : Solves a b (K z) (N z) (v z) (u z)) :
    (∀ t ∈ Icc a b, ContDiffAt ℂ ∞ (fun w => u w t) z) ∧
    (∃ B, ∀ᶠ w in 𝓝 z, Solves a b (K w) (N w) (v w) (u w) ∧ Bound a b B (u w)) := by
  have hn (z) (hz : z ∈ S) : NonlinOn a b (N z) :=
    fun B hB => (hN B hB).imp fun _ h => h z hz
  have hp := (hK z hz).order
  have h0 := hu.toTraj
  obtain ⟨D, hD, hd0⟩ := h0.bdd_nonneg
  let B := D + 1
  obtain ⟨L, hL⟩ := hN B (add_nonneg hD zero_le_one)
  have hb0 : Bound a b B (u z) := hd0.weaken (le_add_of_nonneg_right zero_le_one)
  let F w := pic a (K w) (N w) (v w)
  let ε := (gain (M * L) p (b - a))⁻¹
  have hg : D + gain (M * L) p (b - a) * ε ≤ B := by
    rw [mul_inv_cancel₀ (gain_pos ..).ne']
  -- Picard step preserves holomorphy by dominated integration.
  have hol {U : Set P} (hop : IsOpen U) (hU : U ⊆ S) {x : P → ℝ → X}
      (hx : ∀ z ∈ U, Traj a b (x z) ∧ Bound a b B (x z))
      (dx : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => x z t) U) :
      ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => F z (x z) t) U := by
    intro t ht
    simp only [F, pic, duhamel, intervalIntegral.integral_of_le ht.1]
    refine ((hdv t ht).mono hU).add <| Holo.differentiableOn_integral hop ?_ ?_ ?_
      ((majorant_integrable hp M a t t).mul_const (L * B + L)).1
    · filter_upwards [ae_restrict_Ioo a t] with s hs
      exact (hd t s hs.1.le hs.2 ht.2).comp
        (differentiableOn_id.prodMk (dx s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
        (fun _ hz => ⟨hU hz, trivial⟩)
    · exact fun z hz =>
        ((hK z (hU hz)).integrable_ball (hL z (hU hz)) (hx z hz).1 (hx z hz).2 ht).1
    · filter_upwards [ae_restrict_Ioo a t] with s hs z hz
      exact (hK z (hU hz)).le' ((hL z (hU hz)).bound_comp (hx z hz).2) ht s hs
  -- Small residual
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS z hz
  let A := C + cost M p (b - a) * (L * B + L)
  have hbF (w) (hw : w ∈ S) : Bound a b A (F w (u z)) :=
    (hC w hw).add ((hK w hw).bound_duhamel ((hL w hw).bound_comp hb0))
  have hsmall : ∀ᶠ w in 𝓝 z, (2 * A / r) * dist w z < ε :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa [ε] using gain_pos (M * L) p (b - a)))
  have hres : ∀ᶠ w in 𝓝 z, w ∈ S ∧ Bound a b ε (F w (u z) - u z) := by
    have hdF := hol hS (Subset.refl _) (x := fun _ => u z)
      (fun _ _ => ⟨h0, hb0⟩) (fun _ _ => differentiableOn_const _)
    filter_upwards [hsmall, ball_mem_nhds z hr] with w hs hw
    refine ⟨hrS hw, fun t ht => ?_⟩
    rw [Pi.sub_apply, ← dist_eq_norm, hu.eqn ht]
    exact (Holo.dist_le hr ((hdF t ht).mono hrS)
      (fun w' hw' => hbF w' (hrS hw') ht) hw).trans hs.le
  -- Work on a neighborhood U of z
  obtain ⟨U, hU, hopen, hzU⟩ := _root_.mem_nhds_iff.mp hres
  have hUS : U ⊆ S := fun _ hw => (hU hw).1
  let x w (n : ℕ) := (F w)^[n] (u z)
  have hs (w n) : x w (n + 1) = F w (x w n) := Function.iterate_succ_apply' ..
  have near (w) (hw : w ∈ U) :=
    (hK w (hUS hw)).exists_near (hL w (hUS hw)) (hv w (hUS hw)) h0 hd0 (hU hw).2 hg
  have hdx (n) : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun w => x w n t) U := by
    induction n with
    | zero => exact fun _ _ => differentiableOn_const _
    | succ n ih =>
      simp only [hs]
      exact hol hopen hUS (fun _ hw => (near _ hw).1 n) ih
  have tail (w) (hw : w ∈ U) :
      (Solves a b (K w) (N w) (v w) (u w) ∧ Bound a b B (u w)) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => x w n t) atTop (𝓝 (u w t)) := by
    have hw' := hUS hw
    obtain ⟨y, hy, hb, -, ht⟩ := (near w hw).2
    have hsel := hselect w hw' ⟨y, hy⟩
    have he := hsel.unique (hK w hw') (hn w hw') hy
    exact ⟨⟨hsel, hb.congr he⟩, fun t hs => by rw [he hs]; exact ht t hs⟩
  constructor
  · intro t ht
    have hd := Holo.differentiableOn_of_tendsto hopen
      (Eventually.of_forall fun n => hdx n t ht)
      (Eventually.of_forall fun n w hw => ((near w hw).1 n).2 ht)
      (fun w hw => (tail w hw).2 t ht)
    exact (Holo.contDiffOn hopen hd).contDiffAt (hopen.mem_nhds hzU)
  · refine ⟨B, ?_⟩
    filter_upwards [hopen.mem_nhds hzU] with w hw using (tail w hw).1

end Volterra

end

end

end OAI.Analysis
