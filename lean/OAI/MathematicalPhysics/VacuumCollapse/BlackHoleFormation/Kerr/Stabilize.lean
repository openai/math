module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.StabilizePointwise
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Spec
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# From raw-field estimates to settling estimates

We collect the estimates to be used on and after the gauge handoff.
An important consequence of the different weights on different
fields: the error in normal speed gains a factor x and is integrable,
even if errors in metric derivatives only decay slowly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stabilize

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Slow envelope

A fast estimate is given via weighted square summability over blocks of
size 32. Convert it to a slowly varying majorant, with tail integral decay
like `(1+t)^(-1/100)`. First on block indices, split off that decay and
sum the remaining bounds in ℓ¹. Then replace the indicators by exponential
bumps.

We include an initial allowance (for the estimates before gauge handoff)
and a time offset (the gauge handoff time).
-/

section
open scoped SmoothBranching.RealArith

open Filter Set
open scoped Topology ContDiff

open Real

structure Envelope (E : ℝ → ℝ) (B : ℝ) : Prop where
  cont : Continuous E
  nonneg : ∀ t, 0 ≤ E t
  bound : ∀ t, E t ≤ B * decay t
  slow : ∀ t s, E t ≤ exp (0.001 * |t - s|) * E s
  tail : ∀ t u, 0 ≤ t → t ≤ u → (∫ s in t..u, E s) ≤ B * decay t

theorem decay_pos (t : ℝ) : 0 < decay t := by unfold decay; positivity

theorem decay_le_one (t : ℝ) : decay t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)

theorem decay_compare {s t : ℝ} (h : |t-s| ≤ 1) :
    decay s ≤ 2 * decay t := by
  have hst : (1 + |t|) / 2 ≤ 1 + |s| := by
    rarith [h, abs_sub_abs_le_abs_sub t s, abs_nonneg s]
  calc
    _ ≤ ((1 + |t|)/2) ^ (-0.01 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hst (by norm_num)
    _ = 2 ^ (0.01 : ℝ) * decay t := by
      rw [div_rpow (by positivity) (by positivity), Real.rpow_neg (x := 2) (by positivity),
        div_inv_eq_mul, mul_comm]; rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (decay_pos _).le
      exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

theorem decay_lim : Tendsto decay atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.01)).comp
    (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop)

theorem Envelope.scale {E : ℝ → ℝ} {B B' C : ℝ} (h : Envelope E B)
    (hC : 0 ≤ C) (hB : C * B ≤ B') : Envelope (fun t => C * E t) B' where
  cont := continuous_const.mul h.cont
  nonneg t := mul_nonneg hC (h.nonneg t)
  bound t := by
    refine (mul_le_mul_of_nonneg_left (h.bound t) hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (decay_pos _).le
  slow t s := by
    refine (mul_le_mul_of_nonneg_left (h.slow t s) hC).trans ?_
    rw [mul_left_comm]
  tail t u ht htu := by
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.tail t u ht htu) hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (decay_pos _).le

def block (i : ℕ) : Set ℝ := Icc (32*i) (32*i+32)

theorem exists_block {t : ℝ} (ht : 0 ≤ t) : ∃ i, t ∈ block i :=
  ⟨⌊t/32⌋₊, by rarith [Nat.floor_le (by positivity : 0 ≤ t/32)],
    by rarith [Nat.lt_floor_add_one (t/32)]⟩

def charge (e : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (1+t) ^ (- (9/16) : ℝ) * e i

structure Mass (e : ℕ → ℝ) (b : ℝ) : Prop where
  size : 0 ≤ b
  nonneg : ∀ i, 0 ≤ e i
  partials : ∀ n, ∑ i ∈ Finset.range n, (e i)^2 ≤ b^2

variable {e : ℕ → ℝ} {b : ℝ}

theorem Mass.bound (h : Mass e b) (i : ℕ) : e i ≤ b := by
  apply le_of_sq_le_sq _ h.size
  refine le_trans ?_ (h.partials (i+1))
  exact Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (by simp)

theorem Mass.charge_decay (h : Mass e b) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    charge e i t ≤ b * decay t := by
  unfold charge decay
  rw [mul_comm b, abs_of_nonneg ht]
  gcongr
  · exact h.nonneg i
  · exact le_add_of_nonneg_right ht
  · norm_num
  · exact h.bound i

namespace Envelope
open scoped SmoothBranching.DecArith

private def w (t : ℝ) : ℝ := (100 + |t|)^(-0.01 : ℝ)

private theorem w_pos (t : ℝ) : 0 < w t := by unfold w; positivity

private theorem w_le {s t : ℝ} (h : |s| ≤ |t|) : w t ≤ decay s :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add (by norm_num) h) (by norm_num)

private theorem w_slow (t s : ℝ) : w t ≤ exp (0.0005 * |t-s|) * w s := by
  have he : (100 + |s|) / exp (0.05 * |t-s|) ≤ 100 + |t| := by
    rw [div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    have hs := abs_sub_abs_le_abs_sub s t
    rw [abs_sub_comm s] at hs
    darith [hs, abs_nonneg (t-s), mul_nonneg (abs_nonneg t) (abs_nonneg (t-s))]
  unfold w
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num)).trans ?_
  rw [div_rpow (by positivity) (by positivity), ← exp_mul, div_eq_mul_inv,
    ← exp_neg, show -(0.05 * |t-s| * -0.01) = 0.0005 * |t-s| by ring, mul_comm]

private theorem w_cont : Continuous w :=
  (continuous_const.add continuous_id.abs).rpow_const fun t =>
    Or.inl (by change 100 + |t| ≠ 0; positivity)

private def bump (c s : ℝ) : ℝ := exp (-0.0005 * |s-c|)

private theorem bump_cont (c : ℝ) : Continuous (bump c) := by unfold bump; fun_prop

private theorem bump_pos (c s : ℝ) : 0 < bump c s := exp_pos _

private theorem bump_le (c s : ℝ) : bump c s ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))

private theorem bump_slow (c t s : ℝ) :
    bump c t ≤ exp (0.0005 * |t-s|) * bump c s := by
  unfold bump
  rw [← exp_add, exp_le_exp, abs_sub_comm t s]
  darith [abs_sub_le s t c]

open MeasureTheory intervalIntegral in
private theorem bump_integral (c t u : ℝ) :
    (∫ s in t..u, bump c s) ≤ 4000 := by
  have ii (a b : ℝ) : IntervalIntegrable (bump c) volume a b :=
    (bump_cont c).intervalIntegrable _ _
  have bound (a b k M : ℝ) (hab : a ≤ b) (hk : M * k = 1)
      (lo : -0.0005 ≤ k) (hi : k ≤ 0.0005) :
      (∫ s in a..b, bump c s) ≤ M * exp (k*(b-c)) - M * exp (k*(a-c)) := by
    let F (s : ℝ) := M * exp (k*(s-c))
    have d (s : ℝ) : HasDerivAt F (exp (k*(s-c))) s := by
      convert! (((hasDerivAt_id' s).sub_const c).const_mul k).exp.const_mul M using 1
      linear_combination - exp (k*(s-c)) * hk
    have jj : IntervalIntegrable (fun s => exp (k*(s-c))) volume a b :=
      (by fun_prop : Continuous (fun s => exp (k*(s-c)))).intervalIntegrable _ _
    change _ ≤ F b - F a
    rw [← integral_eq_sub_of_hasDerivAt (fun s _ => d s) jj]
    apply integral_mono_on hab (ii ..) jj
    intro s _
    apply exp_le_exp.mpr
    rcases le_total 0 (s-c) with h|h
    · rw [abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right lo h
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul, neg_neg]
      exact mul_le_mul_of_nonpos_right hi h
  have rev (a b : ℝ) (h : b ≤ a) : (∫ s in a..b, bump c s) ≤ 2000 := by
    refine le_trans ?_ (by norm_num : (0:ℝ) ≤ 2000)
    rw [integral_symm, neg_nonpos]
    exact integral_nonneg h (fun _ _ => (bump_pos ..).le)
  rw [← integral_add_adjacent_intervals (ii t c) (ii c u),
    show (4000 : ℝ) = 2000 + 2000 by norm_num]
  apply add_le_add
  · rcases le_total c t with h|h
    · exact rev _ _ h
    refine (bound _ _ 0.0005 2000 h (by norm_num) (by norm_num) le_rfl).trans ?_
    rw [sub_self, mul_zero, exp_zero, mul_one]
    exact sub_le_self _ (by positivity)
  · rcases le_total u c with h|h
    · exact rev _ _ h
    refine (bound _ _ (-0.0005) (-2000) h (by norm_num) le_rfl (by norm_num)).trans ?_
    rw [sub_self, mul_zero, exp_zero, mul_one, neg_mul, sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

open intervalIntegral in
private theorem build {m : ℕ → ℝ} {A : ℝ} (nn : ∀ i, 0 ≤ m i)
    (sm : Summable m) (bound : ∑' i, m i ≤ A) :
    ∃ E, Envelope E (4000 * A) ∧
      ∀ (i : ℕ) t, m i * bump (32*i) t * w t ≤ E t := by
  let f (i : ℕ) (t : ℝ) := m i * bump (32*i) t
  let S (t : ℝ) := ∑' i, f i t
  have fn i t : 0 ≤ f i t := mul_nonneg (nn i) (bump_pos ..).le
  have fl i t : f i t ≤ m i := mul_le_of_le_one_right (nn i) (bump_le ..)
  have fc i : Continuous (f i) := continuous_const.mul (bump_cont _)
  have fd i t : ‖f i t‖ ≤ m i := by rw [norm_of_nonneg (fn ..)]; exact fl ..
  have sf t : Summable (fun i => f i t) := sm.of_nonneg_of_le (fn · t) (fl · t)
  have sn t : 0 ≤ S t := tsum_nonneg (fn · t)
  have sc : Continuous S := continuous_tsum fc sm fd
  refine ⟨fun t => S t * w t,
    ⟨sc.mul w_cont, fun t => mul_nonneg (sn t) (w_pos _).le, ?_, ?_, ?_⟩,
    fun i t => mul_le_mul_of_nonneg_right ((sf t).le_tsum i (fun _ _ => fn ..)) (w_pos _).le⟩
  · intro t
    have h : S t ≤ A := ((sf t).tsum_le_tsum (fl · t) sm).trans bound
    exact mul_le_mul_of_nonneg (by rarith [h, sn t]) (w_le le_rfl) (sn t) (decay_pos _).le
  · intro t s
    have h : S t ≤ exp (0.0005 * |t-s|) * S s := by
      unfold S
      rw [← tsum_mul_left]
      refine (sf t).tsum_le_tsum ?_ ((sf s).mul_left _)
      intro i
      unfold f
      rw [mul_left_comm _ (m i)]
      exact mul_le_mul_of_nonneg_left (bump_slow ..) (nn i)
    rw [show (0.001 : ℝ) = 0.0005 + 0.0005 by norm_num, add_mul, exp_add, mul_mul_mul_comm]
    exact mul_le_mul h (w_slow t s) (w_pos _).le ((sn t).trans h)
  · intro t u ht htu
    calc
      _ ≤ ∫ s in t..u, S s * decay t := by
        apply integral_mono_on htu ((sc.mul w_cont).intervalIntegrable _ _)
          ((sc.mul continuous_const).intervalIntegrable _ _)
        exact fun s hs => mul_le_mul_of_nonneg_left
          (w_le (by rw [abs_of_nonneg ht]; exact hs.1.trans (le_abs_self _))) (sn _)
      _ ≤ _ := ?_
    rw [integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ (decay_pos _).le
    apply le_of_tendsto' ((tendstoUniformly_tsum_nat sm fd).tendstoUniformlyOn
      |>.tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall fun n =>
        (continuous_finsetSum _ (fun i _ => fc i)).continuousOn))
    intro n
    rw [integral_finsetSum fun i _ => (fc i).intervalIntegrable _ _, mul_comm 4000]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((sm.sum_le_tsum (Finset.range n) (fun i _ => nn i)).trans bound) (by norm_num))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (bump_integral ..) (nn i)

private def c (i : ℕ) : ℝ := (1 + (i:ℝ)) ^ (-0.5525 : ℝ)

private theorem c_pos (i : ℕ) : 0 < c i := by unfold c; positivity

private theorem summable_c_sq : Summable (fun i => c i ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-0.5525 : ℝ) + -0.5525 < -1))
  refine h.congr (fun i => ?_)
  rw [Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ), Real.rpow_add (by positivity), sq]
  rfl

private def K : ℝ := exp 1 * (101:ℝ) ^ (0.01 : ℝ)

private theorem K_pos : 0 < K := by unfold K; positivity

private theorem lower {i : ℕ} {s t : ℝ} (hs : s ∈ block i) (ht : |t-s| ≤ 1) :
    (1+s) ^ (-(9/16) : ℝ) ≤ K * (c i * bump (32*i) t * w t) := by
  have h₀ : (i:ℝ) ≤ s := by rarith [hs.1, Nat.cast_nonneg (α := ℝ) i]
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg i).trans h₀
  have hc : (1+s)^(-0.5525 : ℝ) ≤ c i :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl h₀) (by norm_num)
  have hb : 1 ≤ exp 1 * bump (32*i) t := by
    rw [bump, ← exp_add, one_le_exp_iff]
    have : |t - 32*i| ≤ 33 := by rw [abs_le]; constructor <;>
      rarith [hs.1, hs.2, (abs_le.mp ht).1, (abs_le.mp ht).2]
    darith [this]
  have hw : (1+s)^(-0.01 : ℝ) ≤ (101:ℝ)^(0.01 : ℝ) * w t := by
    rw [← inv_mul_le_iff₀ (by positivity), ← Real.rpow_neg (by norm_num),
      ← mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have h := abs_sub_abs_le_abs_sub t s
    rw [abs_of_nonneg hs₀] at h
    rarith [h, hs₀, ht]
  rw [show (-(9/16) : ℝ) = -0.5525 + -0.01 by norm_num, Real.rpow_add (by positivity)]
  apply le_trans (mul_le_mul (hc.trans (le_mul_of_one_le_right (c_pos _).le hb)) hw
    (by positivity) (mul_nonneg (c_pos _).le (zero_le_one.trans hb)))
  apply le_of_eq
  unfold K
  ring

@[no_expose] def factor : ℝ := K * 4000 * (√(∑' i, c i ^ 2) + 1)

theorem exists_majorant (h : Mass e b) :
    ∃ E, Envelope E (factor * b) ∧ (∀ t : ℝ, |t| ≤ 1 → b ≤ E t) ∧
      ∀ (i : ℕ) (s t : ℝ), s ∈ block i → |t-s| ≤ 1 → charge e i s ≤ E t := by
  let δ (i : ℕ) := if i = 0 then b else 0
  let m (i : ℕ) := c i * e i + δ i
  have hb := h.size
  have ce i := mul_nonneg (c_pos i).le (h.nonneg i)
  have dn i : 0 ≤ δ i := by unfold δ; split <;> positivity
  have mn i : 0 ≤ m i := add_nonneg (ce i) (dn i)
  have bound (n : ℕ) : ∑ i ∈ Finset.range n, m i ≤ (√(∑' i, c i ^ 2) + 1) * b := by
    rw [add_mul, one_mul]
    unfold m
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_
      apply mul_le_mul (sqrt_le_sqrt (summable_c_sq.sum_le_tsum _ (fun _ _ => sq_nonneg _)))
        _ (sqrt_nonneg _) (sqrt_nonneg _)
      exact (sqrt_le_sqrt (h.partials n)).trans (sqrt_sq hb).le
    · simp [δ]
      split <;> [exact le_rfl; exact hb]
  have sm := summable_of_sum_range_le mn bound
  obtain ⟨E, hE, lo⟩ := build mn sm (sm.tsum_le_of_sum_range_le bound)
  have aux (i : ℕ) (s t r : ℝ) (hs : s ∈ block i) (ht : |t-s| ≤ 1)
      (hr : 0 ≤ r) (hm : c i * r ≤ m i) :
      (1+s) ^ (-(9/16) : ℝ) * r ≤ K * E t := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower hs ht) hr
      _ = K * (c i * r * bump (32*i) t * w t) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ K_pos.le
        refine le_trans ?_ (lo i t)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm (bump_pos ..).le) (w_pos _).le
  refine ⟨fun t => K * E t, hE.scale K_pos.le (by unfold factor; exact le_of_eq (by ring)),
    ?_, fun i s t hs ht => aux i s t (e i) hs ht (h.nonneg i) (le_add_of_nonneg_right (dn i))⟩
  intro t ht
  have hm : c 0 * b ≤ m 0 := by
    unfold m δ
    nth_rw 1 [show c 0 = 1 by simp [c]]
    rw [one_mul, ite_eq_left rfl]
    exact le_add_of_nonneg_left (ce 0)
  simpa using aux 0 0 t b (by simp [block]) (by simpa) hb hm

end Envelope

open intervalIntegral in
theorem Envelope.limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {E : ℝ → ℝ} {p : ℝ → F} (h : Envelope E b)
    (cd : ContDiff ℝ 1 p) (rate : ∀ t, ‖deriv p t‖ ≤ E t) :
    ∃ q, Tendsto p atTop (𝓝 q) ∧ ∀ t : ℝ, 0 ≤ t → ‖p t - q‖ ≤ b * decay t := by
  have d := cd.continuous_deriv le_rfl
  have bound (t u : ℝ) (ht : 0 ≤ t) (hu : t ≤ u) : dist (p u) (p t) ≤ b * decay t := by
    rw [dist_eq_norm, ← integral_deriv_eq_sub (fun _ _ => cd.differentiable one_ne_zero _)
      (d.intervalIntegrable t u)]
    refine (norm_integral_le_integral_norm hu).trans (le_trans ?_ (h.tail _ _ ht hu))
    exact integral_mono_on hu (d.norm.intervalIntegrable ..) (h.cont.intervalIntegrable ..)
      (fun s _ => rate s)
  have hc : Cauchy (map p atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((decay_lim.const_mul b).eventually (gt_mem_nhds (lt_of_eq_of_lt (mul_zero b) (half_pos hε))))).exists
    refine ⟨Metric.ball (p t) (ε/2), eventually_map.mpr ((eventually_ge_atTop t).mono
      (fun u hu => (bound t u ht hu).trans_lt ht')), ?_⟩
    exact fun x hx y hy => (dist_triangle_right x y (p t)).trans_lt (by
      simpa using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))
  obtain ⟨q, hq⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨q, hq, fun t ht => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact le_of_tendsto (hq.dist tendsto_const_nhds)
    ((eventually_ge_atTop t).mono (fun u hu => bound t u ht hu))

end

/-!
## Reading estimates after handoff

Here time has origin at gauge handoff. We work at a point `z` in the
closed-at-initial-face cylinder of the raw-field solver. All estimates
of `Settles` are obtained pointwise there. In particular, in comparing
to a stationary model we must freeze the drifting parameter; its
positive-order derivatives are fast errors.

We separate:

* `At` -- pointwise data from solver estimates. One error size `b`
  global and a smaller size `τ` local (integrable).
* `Late` -- a solution with those data at a point, using fixed smallness
  constants just to keep parameters in range.
* `Rates` -- sufficient further smallness and an overall estimate
  constant, including also estimates needed before handoff.
-/

open SmoothBranching
open scoped Extensions.Matrix

open Filter Set
open scoped Topology ContDiff

open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Elementwise

open Outer

variable {k : ℕ} {p z : V 4} {b τ : ℝ}

private theorem jnorm_via_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f t) (hv : ‖f t‖ ≤ b)
    (hd : jnorm k (deriv f) t ≤ b) : jnorm (k+1) f t ≤ b := by
  rw [jnorm_succ']
  refine max_le hv (le_trans ?_ hd)
  let L := (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry
  have h : fderiv ℝ f = fun s => L.toContinuousLinearMap (deriv f s) :=
    funext fun s => ContinuousLinearMap.ext fun r => fderiv_eq_smul_deriv r
  rw [h]
  apply jnorm_clm_comp_of_le_one _ _ L.norm_toContinuousLinearMap_le
  have hk : (k : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast (WithTop.coe_le_coe.mpr le_top)
  exact (hf.fderiv_right hk).clm_apply contDiffAt_const

structure At (k : ℕ) (z : V 4) (a : V 4 → Frm TAlg) (q : ℝ → V 4) (b τ : ℝ) : Prop where
  decay_bound : τ ≤ b * decay (z 0)
  value : ‖q (z 0)‖ ≤ b
  deriv_bound : jnorm (k+1) (deriv q) (z 0) ≤ τ
  legs_two : bnorm2 k 0.875 (legs ∘ a) z ≤ b * decay (z 0)
  legs_fast : bnorm k (legs ∘ a) z ≤ τ
  lam_fast : ‖fun i => (a z i).lam‖ ≤ τ

namespace At

variable {a : V 4 → Frm TAlg} {q : ℝ → V 4}
variable (d : At k z a q b τ)
include d

theorem nonneg : 0 ≤ τ := (jnorm_nonneg ..).trans d.deriv_bound

theorem slow_le : b * decay (z 0) ≤ b :=
  mul_le_of_le_one_right ((norm_nonneg _).trans d.value) (decay_le_one _)

theorem le : τ ≤ b := d.decay_bound.trans d.slow_le

theorem jet (cd : ContDiffAt ℝ ∞ q (z 0)) : jnorm (k+2) q (z 0) ≤ b :=
  jnorm_via_deriv cd d.value (d.deriv_bound.trans d.le)

omit d

theorem exists_envelope (est : Estimate full (k+1) a q b) (hb : 0 ≤ b) :
    ∃ E, Envelope E (Envelope.factor * b) ∧ (∀ t : ℝ, |t| ≤ 1 → b ≤ E t) ∧
      ∀ z ∈ full, ∃ τ, At k z a q b τ ∧ τ ≤ E (z 0 + 0.005) := by
  obtain ⟨e, ne, be, bl⟩ := est.blocks
  have mass : Mass e b := ⟨hb, ne, be⟩
  obtain ⟨E, hE, early, late⟩ := Envelope.exists_majorant mass
  refine ⟨E, hE, early, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := exists_block hz.1
  refine ⟨charge e i (z 0), ?_, late i _ _ hi (by norm_num)⟩
  have s := est.uniform z hz
  have f := bl i z hz hi
  have ht := hz.1
  have ht' : 0 < 1 + z 0 := by positivity
  rw [slow, max_le_iff, ← le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht' _),
    ← Real.rpow_neg ht'.le, max_le_iff] at s
  rw [fast, ← le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht' _),
    ← Real.rpow_neg ht'.le, max_le_iff, max_le_iff] at f
  refine ⟨mass.charge_decay i ht, s.1, f.1, ?_, (bnorm_mono (Nat.le_succ k)).trans f.2.1,
    (norm_le_bnorm ..).trans f.2.2⟩
  rw [decay, abs_of_nonneg ht, mul_comm]
  exact (bnorm2_mono (Nat.le_succ k)).trans s.2.2

theorem exists_at (est : Estimate full (k+1) a q b) (hb : 0 ≤ b) (hz : z ∈ full) :
    ∃ τ, At k z a q b τ := by
  obtain ⟨_, _, _, h⟩ := exists_envelope est hb
  obtain ⟨τ, d, _⟩ := h z hz
  exact ⟨τ, d⟩

end At

structure Rates (k : ℕ) (C r : ℝ) : Prop where
  one : 1 ≤ C
  pos : 0 < r
  small : r ≤ 1/400
  metric : MetricLip k C
  raw : ∀ {z p}, x z ∈ Ioc 0 0.6 → p ∈ rangeP →
    ∀ {a : Raw} {b : ℝ}, b ≤ r → ‖leg (a - Model.raw p z)‖ ≤ b →
    ‖lam (a - Model.raw p z)‖ ≤ b →
    |x z * Outer.ratio (x z) (covX z) a.metric (lam a)
      - speedX (Model.g p) z| ≤ x z * (C*b)
  early : ∀ {p z g b}, p ∈ rangeP → z 0 ∈ Icc (-1) 1 →
    x z ∈ Ioc 0 0.6 → VacuumAt ∞ g z → (∀ᶠ y in 𝓝 z, (g y).IsSymm) →
    bnorm2 0 0.5 (g - Model.g p) z ≤ b → b ≤ r →
    |speedX g z - speedX (Model.g p) z| ≤ x z * (C*b)

theorem rates [ConformalAPI] [ReadAPI] [Model.Solution] (k : ℕ) :
    ∃ C r, Rates k C r := by
  obtain ⟨M, _, m⟩ := metricLip k
  obtain ⟨L, s, _, hs, l⟩ := raw_speed_lip
  obtain ⟨A, t, _, ht, a⟩ := early_speed_lip
  let C := max (max 1 M) (max L A)
  let r := min (1/400) (min s t)
  obtain ⟨⟨one, cm⟩, cl, ca⟩ : (1 ≤ C ∧ M ≤ C) ∧ L ≤ C ∧ A ≤ C := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  obtain ⟨small, rs, rt⟩ : r ≤ 1/400 ∧ r ≤ s ∧ r ≤ t := by
    rw [← le_min_iff, ← le_min_iff]
  refine ⟨C, r, one, by unfold r; positivity, small, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun j j' h d => (m.two j j' h d).trans
      (mul_le_mul_of_nonneg_right cm ((jnorm_nonneg ..).trans h))
  · exact fun j j' h d => (m.conormal j j' h d).trans
      (mul_le_mul_of_nonneg_right cm ((jnorm_nonneg ..).trans h))
  · intro z p hx hp u b hb he hl
    exact (l hx hp (hb.trans rs) he hl).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cl ((norm_nonneg _).trans he)) hx.1.le)
  · intro p z g b hp hz hx v sy d hb
    exact (a hp hz hx v sy d (hb.trans rt)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ca ((bnorm2_nonneg ..).trans d)) hx.1.le)

theorem mem_rangeP_small (hp : ‖p‖ ≤ 1/400) : p ∈ rangeP :=
  mem_rangeP.mpr (hp.trans (by norm_num))

def late (h : Hist) : Field := Raw.metric ∘ h.u

structure Late (k : ℕ) (p : V 4) (u : V 4 → Raw) (h : Hist) (z : V 4) (b τ : ℝ) : Prop where
  mem : z ∈ full
  hp : ‖p‖ ≤ 1/400
  hb : b ≤ 1/400
  solves : Solves p u h
  data : At k z h.errA (perr h) b τ

private theorem full_band : ∀ z ∈ full, x z ∈ Ioo 0 (9/10) :=
  fun _ hz => ⟨hz.2.1, hz.2.2.trans_lt (by norm_num)⟩

namespace Late

variable {u : V 4 → Raw} {h : Hist} {C r : ℝ}
variable (l : Late k p u h z b τ)
include l

theorem perr_eq : perr h = h.p - fun _ => p := by
  unfold perr
  rw [l.solves.start 0 (by simp)]
  rfl

theorem cd : ContDiffAt ℝ ∞ h.p (z 0) := l.solves.smooth _ l.mem.1

theorem near : ‖h.p (z 0) - p‖ ≤ b := by
  have v := l.data.value
  rw [l.perr_eq] at v
  exact v

theorem param : h.p (z 0) ∈ rangeP :=
  mem_rangeP.mpr ((norm_le_norm_sub_add _ p).trans
    ((add_le_add (l.near.trans l.hb) l.hp).trans (by norm_num)))

theorem deriv_bound : jnorm (k+1) (deriv h.p) (z 0) ≤ τ := by
  have d := l.data.deriv_bound
  unfold perr at d
  rwa [deriv_sub_const_fun] at d

theorem rate : ‖deriv h.p (z 0)‖ ≤ τ :=
  (norm_le_jnorm ..).trans l.deriv_bound

theorem jet_minus : jnorm (k+2) (h.p - fun _ => h.p (z 0)) (z 0) ≤ τ := by
  apply jnorm_via_deriv (l.cd.sub contDiffAt_const)
  · simpa using l.data.nonneg
  · change jnorm _ (deriv (fun t => h.p t - _)) _ ≤ _
    rw [deriv_sub_const_fun]
    exact l.deriv_bound

theorem jet : LegJet k z h.p (leg ∘ h.u) := by
  have hb : b ≤ 1 := l.hb.trans (by norm_num)
  have hk : (k:ℕ∞ω) + 2 ≤ ∞ := WithTop.coe_le_coe.mpr (show (k:ℕ∞)+2 ≤ ⊤ from le_top)
  refine ⟨⟨⟨l.mem.2.1, l.mem.2.2.trans (by norm_num)⟩, l.param, l.cd.of_le hk,
      jnorm_via_deriv l.cd ((mem_rangeP.mp l.param).trans (by norm_num))
        (l.deriv_bound.trans (l.data.le.trans hb))⟩,
    leg.contDiff.comp_contDiffAt z ((l.solves.near z l.mem).self_of_nhds.1.of_le hk),
    l.data.legs_two.trans (l.data.slow_le.trans hb)⟩

theorem vacuum [ReadAPI] : VacuumAt ∞ (late h) z :=
  vacuum_iff.mp (ReadAPI.metric full_band l.solves.near).1 z l.mem

variable (R : Rates k C r)
include R

theorem close : bnorm2 k 0.875 (late h - Model.g p) z ≤ C*b := by
  refine R.metric.two_model l.jet (mem_rangeP_small l.hp) ?_
    (l.data.legs_two.trans l.data.slow_le)
  rw [← l.perr_eq]
  exact l.data.jet (l.cd.sub contDiffAt_const)

theorem two : bnorm2 k 0.875 (late h - Model.g (h.p (z 0))) z ≤ C*(b * decay (z 0)) :=
  R.metric.two_model l.jet l.param (l.jet_minus.trans l.data.decay_bound) l.data.legs_two

theorem conormal : bnorm k (late h - Model.g (h.p (z 0))) z ≤ C*τ :=
  R.metric.conormal_model l.jet l.param l.jet_minus l.data.legs_fast

theorem inward [ReadAPI] (small : b ≤ r) :
    |speedX (late h) z - speedX (Model.g (h.p (z 0))) z| ≤ x z * (C*τ) := by
  rw [late, (ReadAPI.metric full_band l.solves.near).2 z l.mem]
  have leg_bound := (norm_le_bnorm ..).trans l.data.legs_fast
  exact R.raw l.jet.path.xz l.param (l.data.le.trans small) leg_bound l.data.lam_fast

theorem pair {u' : V 4 → Raw} {h' : Hist} {b' τ' d : ℝ}
    (l' : Late k p u' h' z b' τ')
    (est : Estimate full (k+1) (h.errA - h'.errA) (perr h - perr h') d) (hd : 0 ≤ d) :
    bnorm2 k 0.875 (late h - late h') z ≤ C*d := by
  rw [l.perr_eq, l'.perr_eq, sub_sub_sub_cancel_right] at est
  obtain ⟨_, m⟩ := At.exists_at est hd l.mem
  exact R.metric.two l.jet l'.jet (m.jet (l.cd.sub l'.cd)) (m.legs_two.trans m.slow_le)

end Late

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stabilize
