module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Target
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Analysis.PSeries
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

/-!
# Schedules for Theorem B

Principles for building rates, and the case of finite lower power.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter MeasureTheory NC Set

variable {n : ℕ} {m : Mass (Fin n)} {z : ℝ}

/-- Context for numerical schedules, with size = schedule index. -/
def ticker : Ctx ℕ := Ctx.blank id ⊤

/-! ### Computing as a function of schedule index -/

variable {α β : Type} {C : Ctx α} {j : α → ℕ}

theorem ticker_runs : Runs .nc ticker (fun j => j) :=
  Runs.n

theorem ticker_poly : ticker.Poly (fun j => j) :=
  IsPoly.self

theorem read_ticker [Encode β] {e : ℕ → β} (he : Runs .nc ticker e)
    (hj : Runs .nc C j) (hp : C.Poly j) :
    Runs .nc C (fun a => e (j a)) :=
  he.feed tendsto_top hp hj (Runs.const _)

theorem read_ticker_q {q : ℕ → ℝ} (hq : RunsQ .nc ticker q)
    (hj : Runs .nc C j) (hp : C.Poly j) :
    RunsQ .nc C (fun a => q (j a)) := by
  obtain ⟨_, hr, he⟩ := hq
  exact ⟨_, read_ticker hr hj hp, tendsto_top.eventually he⟩

theorem ticker_chat [Encode β] {e : ℕ → β} (I) (he : Runs .nc ticker e) :
    Chat m {z} (fun _ _ => e) I :=
  ⟨0, fun _ hj _ _ => (read_ticker he hj.runs hj.poly).up⟩

theorem approx_ticker {S : ℕ → ℝ} (hs : RunsR .nc ticker S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, RunsQ .nc ticker T ∧ ∀ j, |S j - T j| ≤ δ := by
  obtain ⟨k, hk⟩ := (Guarded.const (C := ticker) hδ).exists_lt
  obtain ⟨T, ht, he⟩ := hs.approxQ k
  exact ⟨T, ht, eventually_top.mp ((he.and hk).mono fun _ h => h.1.trans h.2.le)⟩

theorem soft_nc {S : ℕ → ℝ} (hs : RunsR .nc ticker S) : Soft m z S := by
  apply ApproxChat.soft
  intro δ hδ
  obtain ⟨T, ht, he⟩ := approx_ticker hs hδ
  exact ⟨fun _ => T, ⟨0, fun _ hj _ => read_ticker_q ht hj.runs hj.poly⟩, fun _ _ => he⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates

/-!
## Schedules for prescribed powers

For Theorem B: design of the schedules with finite lower power.
Alternate two slopes on doubly-exponentially growing runs; for the
unbounded option the same argument works with one of them zero.
When lower and upper finite powers coincide we additionally get Θ
precision. Also here: exponential rate by a zero slope.

We use NC real constants, in particular allowing algebraic powers.

Rates with Θ precision:

* For a linear height profile with nonzero slope, diameter grows like a power
  in the Θ sense, by coarsely reading geometric progressions.
* The zero slope gives the exponential option with Θ precision (here using
  the sharper readings with summable errors).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter Asymptotics Real

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}
variable {z b c γ : ℝ} {S t : ℕ → ℝ}

private theorem theta_of_bounds {f g : ℝ → ℝ} {l : Filter ℝ} {C : ℝ} (hc : 0 < c)
    (hg : ∀ u, 0 < g u)
    (h : ∀ᶠ u in l, c * g u ≤ f u ∧ f u ≤ C * g u) :
    f =Θ[l] g := by
  have ne (u : ℝ) (hu : c * g u ≤ f u) : ‖f u‖ = f u :=
    Real.norm_of_nonneg ((mul_pos hc (hg u)).le.trans hu)
  refine ⟨isBigO_iff.mpr ⟨C, ?_⟩, isBigO_iff.mpr ⟨c⁻¹, ?_⟩⟩
  · filter_upwards [h] with u hu
    rw [ne u hu.1, Real.norm_of_nonneg (hg u).le]
    exact hu.2
  · filter_upwards [h] with u hu
    rw [ne u hu.1, Real.norm_of_nonneg (hg u).le, le_inv_mul_iff₀ hc]
    exact hu.1

theorem Reads.theta (h : Reads m s x b S t) :
    m.endDiam s x =Θ[(m.vf d).endFilter s x] (fun u => spanD b S (idx t u)) := by
  obtain ⟨C, hC, hd⟩ := h.diam
  refine theta_of_bounds (C := C) (inv_pos.mpr hC) (fun _ => spanD_pos ..) ?_
  filter_upwards [h.block] with u hu
  rw [← div_eq_inv_mul]
  exact hd _ u hu

private theorem weight_pow (he : ∀ j, S j = c * j) (j : ℕ) :
    weight b S j = ((2 : ℝ) ^ (-b * c)) ^ j := by
  rw [weight, he, ← mul_assoc, Real.rpow_mul_natCast zero_lt_two.le]

theorem Reads.theta_super (h : Reads m s x b S t) (ht : (m.vf d).life s x = ⊤)
    (he : ∀ j, S j = c * j) (hc : c < 0) (hγ : 1 - 2 * c = 3 * (-c) * γ) :
    m.endDiam s x =Θ[(m.vf d).endFilter s x] (fun u => m.endScale s x u ^ γ) := by
  have hs j : spanD b S j = weight b S j ^ γ := by
    rw [spanD, weight, ← Real.rpow_mul zero_lt_two.le, he]
    congr 1
    linear_combination b * j * hγ / 3
  refine h.theta.trans ?_
  simp only [hs]
  symm
  refine IsTheta.rpow ((m.endScale_tendsto s x).eventually (eventually_ge_atTop 0))
    (Eventually.of_forall fun _ => (weight_pos ..).le) ?_
  obtain ⟨_, ha, hlo⟩ := h.time_lower ht
  obtain ⟨C, hC, hup⟩ := h.time_upper
  let r := (2 : ℝ) ^ (-b * c)
  have hr : 1 < r := Real.one_lt_rpow one_lt_two
    (mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) hc)
  refine theta_of_bounds (C := C * (r / (r - 1))) ha (fun _ => weight_pos ..) ?_
  filter_upwards [h.block, h.tendsto_idx.eventually hlo] with u hu hlo
  rw [Mass.endScale, ite_eq_left ht, mul_assoc]
  refine ⟨hlo.trans hu.1, hu.2.trans ((hup _).trans (mul_le_mul_of_nonneg_left ?_ hC.le))⟩
  simp only [weight_pow he]
  rw [geom_sum_eq hr.ne', div_mul_eq_mul_div, pow_succ']
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hr.le)

theorem Reads.theta_expl (h : Reads m s x b S t) (ht : (m.vf d).life s x ≠ ⊤)
    (he : ∀ j, S j = c * j) (hγ : 1 - 2 * c = 3 * c * γ) :
    m.endDiam s x =Θ[(m.vf d).endFilter s x] (fun u => m.endScale s x u ^ γ) := by
  have hs j : spanD b S j = ((weight b S j)⁻¹) ^ γ := by
    rw [spanD, weight, ← Real.rpow_neg zero_lt_two.le, ← Real.rpow_mul zero_lt_two.le, he]
    congr 1
    linear_combination b * j * hγ / 3
  refine h.theta.trans ?_
  simp only [hs]
  symm
  refine IsTheta.rpow ((m.endScale_tendsto s x).eventually (eventually_ge_atTop 0))
    (Eventually.of_forall fun _ => inv_nonneg.mpr (weight_pos ..).le) ?_
  unfold Mass.endScale
  simp only [ite_eq_right ht]
  apply IsTheta.inv
  have hw := h.finite_iff.mp ht
  obtain ⟨_, ha, hlo⟩ := h.tail_weight hw
  obtain ⟨C, _, hup⟩ := h.tail_upper hw
  refine theta_of_bounds (C := C * ∑' j, weight b S j) ha (fun _ => weight_pos ..) ?_
  filter_upwards [h.block] with u hu
  constructor
  · exact (hlo _).trans (sub_le_sub_left hu.2 _)
  · refine (sub_le_sub_left hu.1 _).trans ((hup _).trans_eq ?_)
    simp only [weight_pow he, pow_add, tsum_mul_left]
    ring

/-! ### Pure exponential -/

private theorem Reads.exp_zero (h : Reads m s x b (fun _ => 0) t)
    (hc : 0 < c) (he : Summable (fun j => step t j - c)) :
    m.Super s x ∧ Law.exp.Holds m s x := by
  obtain ⟨hs, hl, hu⟩ := h.powers_super (fun _ _ _ => le_rfl)
  let k := pitch b / 3 / c
  have hk : 0 < k := div_pos (div_pos (pitch_pos h.pos) (by norm_num)) hc
  refine ⟨hs, ?_, ?_, k, hk, h.theta.trans ?_⟩
  · rw [hl]
    unfold ratio
    simp [recip_zero, Law.lower]
  · rw [hu]
    unfold ratio
    simp [recip_zero, Law.upper]
  let B := ∑' j, |step t j - c|
  have ht j : |t j - t 0 - j * c| ≤ B := by
    have := (Finset.abs_sum_le_sum_abs (fun i => step t i - c) (Finset.range j)).trans
      (he.norm.sum_le_tsum _ (fun _ _ => abs_nonneg _))
    simpa only [Finset.sum_sub_distrib, sum_step, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] using this
  have e j : spanD b (fun _ => 0) j = exp (k * (j * c)) := by
    rw [spanD, Real.rpow_def_of_pos zero_lt_two, mul_zero, sub_zero, mul_comm _ c,
      ← mul_assoc k, div_mul_cancel₀ _ hc.ne']
    unfold pitch
    congr 1
    ring
  refine theta_of_bounds (C := exp (k * (B - t 0))) (exp_pos (k * (-B - c - t 0)))
    (fun _ => exp_pos _) ?_
  filter_upwards [h.block] with u hu
  rw [e, Mass.endScale, ite_eq_left hs.2.1, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp,
    ← mul_add, ← mul_add, mul_le_mul_iff_right₀ hk, mul_le_mul_iff_right₀ hk]
  constructor
  · have he := (abs_le.mp (ht (idx t u+1))).2
    rw [Nat.cast_add, Nat.cast_one] at he
    linear_combination he + hu.2
  · linear_combination (abs_le.mp (ht (idx t u))).1 + hu.1

theorem build_exp (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) :
    BuildSuper n d .exp := by
  intro m z
  apply (Request.entry (a := 0) (by rw [Rat.cast_zero]; exact zero_mem_slopes hn hd)).mono
  rintro _ p _ ⟨i, hi⟩ b hb I
  refine ⟨_, chat_const I i, Budget.const _, fun _ _ => ?_⟩
  have hz : height p (fun _ => i) = fun _ => 0 := by
    funext j
    simp [height, hi]
  rw [hz]
  rintro _ _ _ h ⟨u, hu, he⟩
  exact h.exp_zero (hu i) (by simpa only [weight, mul_zero, Real.rpow_zero, div_one] using he)

/-! ### Alternating runs

`swing a u` alternates steps of height `a ≤ u`. We use it directly for
explosive ends, negated for superhyperbolic ends.
-/

open NC Set
open scoped Topology

def swing (a u : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, if Nat.log 2 (Nat.log 2 k) % 2 = 0 then u else a

namespace Swing

variable {a u : ℝ}

theorem runs (ha : NCConst a) (hu : NCConst u) : RunsR .nc ticker (swing a u) := by
  apply RunsR.sum_range ticker_runs ticker_poly
  intro _ _ _ _ _ _ _
  exact RunsR.ite (by nc) hu.runsR ha.runsR

theorem zero : swing a u 0 = 0 := Finset.sum_range_zero _

private theorem step_eq (j : ℕ) :
    step (swing a u) j = if Nat.log 2 (Nat.log 2 j) % 2 = 0 then u else a := by
  rw [step, swing, Finset.sum_range_succ, swing, add_sub_cancel_left]

theorem steps (h : a ≤ u) (j) : step (swing a u) j ∈ Icc a u := by
  rw [step_eq]
  split
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

theorem mono (ha : 0 ≤ a) (h : a ≤ u) : Monotone (swing a u) :=
  monotone_nat_of_le_succ fun j => sub_nonneg.mp (ha.trans (steps h j).1)

theorem same (j : ℕ) : swing u u j = u * j := by
  simp [swing, mul_comm]

private def start (i : ℕ) := 2 ^ (2 ^ i)

private theorem start_strict : StrictMono start := by
  intro i j h
  exact pow_lt_pow_right₀ one_lt_two (pow_lt_pow_right₀ one_lt_two h)

private theorem start_pos (i) : (0 : ℝ) < start i :=
  Nat.cast_pos.mpr (pow_pos zero_lt_two _)

private theorem start_succ (i) : (start (i+1) : ℝ) = (start i : ℝ) ^ 2 := by
  unfold start
  rw [pow_succ 2 i, pow_mul, Nat.cast_pow]

private theorem start_top : Tendsto (fun i => (start i : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp start_strict.tendsto_atTop

private theorem recur (i) {v : ℝ} (hv : (if i % 2 = 0 then u else a) = v) :
    swing a u (start (i+1)) - swing a u (start i) = (start (i+1) - start i : ℝ) * v := by
  have hle := (start_strict (Nat.lt_succ_self i)).le
  rw [← Finset.sum_Ico_sub _ hle, ← Nat.cast_sub hle, ← Nat.card_Ico,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hj
  have he : Nat.log 2 (Nat.log 2 j) = i :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_log_of_pow_le one_lt_two h₁)
      (Nat.log_lt_of_lt_pow ((pow_pos zero_lt_two _).trans_le h₁).ne' h₂)
  exact (step_eq j).trans (by rw [he]; exact hv)

private def avg (a u : ℝ) (j : ℕ) := swing a u j / j

private theorem bounds (h : a ≤ u) {j : ℕ} (hj : (0 : ℝ) < j) :
    avg a u j ∈ Icc a u :=
  (bounds_of_step zero (steps h) j).imp ((le_div_iff₀' hj).mpr) ((div_le_iff₀' hj).mpr)

private theorem dist_avg (h : a ≤ u) (i) {v : ℝ} (hv : (if i % 2 = 0 then u else a) = v) :
    dist (avg a u (start (i+1))) v ≤ (u-a) / start i := by
  have he : avg a u (start (i+1)) - v = (avg a u (start i) - v) / start i := by
    unfold avg
    rw [div_sub' (start_pos _).ne', div_sub' (start_pos _).ne', div_div]
    congr 1
    · linear_combination recur i hv
    · rw [start_succ, pow_two]
  obtain ⟨h₁, h₂⟩ : v ∈ Icc a u := by
    rw [← hv]
    split
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, h⟩
  obtain ⟨h₃, h₄⟩ := bounds h (start_pos i)
  rw [Real.dist_eq, he, abs_div, abs_of_pos (start_pos _)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, sub_le_sub h₄ h₁⟩) (start_pos _).le
  rw [neg_sub]
  exact sub_le_sub h₃ h₂

private def stop (l i : ℕ) := start (2*i+l+1)

private theorem double_top (l : ℕ) : Tendsto (fun i : ℕ => 2*i+l) atTop atTop :=
  tendsto_atTop_mono (fun _ => by unfold id; omega) tendsto_id

private theorem stop_top (l : ℕ) : Tendsto (stop l) atTop atTop :=
  start_strict.tendsto_atTop.comp ((tendsto_add_atTop_nat 1).comp (double_top l))

private theorem tendsto_avg (h : a ≤ u) (l : ℕ) :
    Tendsto (avg a u ∘ stop l) atTop (𝓝 (if l % 2 = 0 then u else a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_avg h (2*i+l) ?_)
    (tendsto_const_nhds.div_atTop (start_top.comp (double_top l)))
  rw [show (2*i+l) % 2 = l % 2 by omega]

private theorem stop_succ (i) : (stop 0 (i+1) : ℝ) = (stop 0 i : ℝ) ^ 4 := by
  unfold stop
  rw [show 2*(i+1)+0+1 = 2*i+0+1+1+1 by omega, start_succ, start_succ, ← pow_mul]

private theorem intervals {P : ℕ → Prop} {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ i in atTop, ∀ j, t i ≤ j → j < t (i+1) → P j) : ∀ᶠ j in atTop, P j := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop (t i)).mono fun j hj => ?_
  by_contra hp
  have he : ∀ᶠ k in atTop, t k ≤ j := by
    refine (eventually_ge_atTop i).mono fun k hk => ?_
    induction k, hk using Nat.le_induction with
    | base => exact hj
    | succ k hk ih => exact not_lt.mp fun h => hp (hi k hk j ih h)
  obtain ⟨_, hk, hk'⟩ := (he.and (ht.eventually (eventually_gt_atTop j))).exists
  exact hk'.not_ge hk

/-- Even when the lower step is zero, heights grow faster than logarithm,
since runs are only a power longer than the previous runs. -/
theorem rapid (ha : 0 ≤ a) (h : a ≤ u) (hu : 0 < u) : Rapid (swing a u) := by
  intro p hp
  have he := (tendsto_avg h 0).const_mul p
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp (stop_top 0))).const_mul 8
  have hv := hl.eventually_lt he (by rw [mul_zero]; exact mul_pos hp hu)
  apply (summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded_eventually_nat
  apply intervals (stop_top 0)
  filter_upwards [hv] with i hi
  change 8 * (log (stop 0 i) / stop 0 i) < p * (swing a u (stop 0 i) / stop 0 i) at hi
  have hpos : (0 : ℝ) < stop 0 i := start_pos _
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hpos] at hi
  intro j hlo hhi
  have hj : (0 : ℝ) < j := hpos.trans_le (Nat.cast_le.mpr hlo)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← log_le_log_iff (exp_pos _) (by positivity),
    log_exp, one_div, log_inv, log_pow, neg_mul, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (log_le_log hj (Nat.cast_le.mpr hhi.le)) (Nat.cast_nonneg _)).trans ?_
  rw [stop_succ, log_pow, ← mul_assoc]
  norm_num
  exact hi.le.trans (mul_le_mul_of_nonneg_left (mono ha h hlo) hp.le)

/-! ### Powers at alternating endpoints -/

private theorem limits {f : ℕ → ℝ} {x y : ℝ}
    (hb : ∀ᶠ j in atTop, f j ∈ Icc x y)
    (hx : Tendsto (f ∘ stop 1) atTop (𝓝 x))
    (hy : Tendsto (f ∘ stop 0) atTop (𝓝 y)) :
    liminf f atTop = x ∧ limsup f atTop = y := by
  have hlo := hb.mono fun _ h => h.1
  have hhi := hb.mono fun _ h => h.2
  have hl : atTop.IsBoundedUnder (· ≥ ·) f := ⟨_, hlo⟩
  have hh : atTop.IsBoundedUnder (· ≤ ·) f := ⟨_, hhi⟩
  exact ⟨le_antisymm
      (liminf_le_of_le hl fun _ h => ge_of_tendsto hx ((stop_top 1).eventually h))
      (le_liminf_of_le hh.isCoboundedUnder_ge hlo),
    le_antisymm
      (limsup_le_of_le hl.isCoboundedUnder_le hhi)
      (le_limsup_of_le hh fun _ h => le_of_tendsto hy ((stop_top 0).eventually h))⟩

private def q (r v : ℝ) : ℝ := 3 * v / (1 + r * v)

private theorem q_mono {r v w : ℝ} (hv : 0 < 1 + r*v) (hw : 0 < 1 + r*w) (hle : v ≤ w) :
    q r v ≤ q r w := by
  apply (div_le_div_iff₀ hv hw).mpr
  linear_combination 3 * hle

/-- Power endpoint from slope magnitude v; r=+2 super, −2 explosive. -/
def endpoint (r v : ℝ) : EReal :=
  recip (3 * v / (1 + r * v))

theorem powers {r : ℝ} (h : a ≤ u) (hpos : ∀ v ∈ Icc a u, 0 < 1 + r * v)
    (he : ∀ j, -(2 * S j) = r * swing a u j)
    (hp : PowerPair m s x (ratio S (swing a u))) :
    m.lowerPower s x = endpoint r u ∧ m.upperPower s x = endpoint r a := by
  let f := ratio S (swing a u)
  have ha := hpos a ⟨le_rfl, h⟩
  have hu := hpos u ⟨h, le_rfl⟩
  have hf j (hj : (0 : ℝ) < (j : ℕ)) : q r (avg a u j) = f j := by
    unfold q avg f ratio base
    rw [sub_eq_add_neg, he, ← mul_div_assoc, ← mul_div_assoc, one_add_div hj.ne',
      div_div_div_cancel_right₀ hj.ne']
  have hb : ∀ᶠ j in atTop, f j ∈ Icc (q r a) (q r u) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
    rw [← hf _ hj]
    obtain hv := bounds h hj
    exact ⟨q_mono ha (hpos _ hv) hv.1, q_mono (hpos _ hv) hu hv.2⟩
  have ht v l (hv : 0 < 1 + r*v) (hl : Tendsto (avg a u ∘ stop l) atTop (𝓝 v)) :
      Tendsto (f ∘ stop l) atTop (𝓝 (q r v)) :=
    ((hl.const_mul 3).div ((hl.const_mul r).const_add 1) hv.ne').congr
      (fun _ => hf _ (start_pos _))
  obtain ⟨h₁, h₂⟩ := limits hb (ht a 1 ha (tendsto_avg h 1)) (ht u 0 hu (tendsto_avg h 0))
  exact ⟨hp.1.trans (congrArg recip h₂), hp.2.trans (congrArg recip h₁)⟩

theorem endpoint_zero (r) : endpoint r 0 = ⊤ := by simp [endpoint, recip_zero]

private theorem endpoint_eq {r v : ℝ} (hv : 0 < v) (hγ : 0 < γ)
    (he : 1 + r * v = 3 * v * γ) :
    endpoint r v = (γ : EReal) := by
  rw [endpoint, he, div_mul_eq_div_div, div_self (by positivity), one_div,
    recip_of_pos (inv_pos.mpr hγ), inv_inv]

theorem endpoint_super (hγ : 1 ≤ γ) :
    endpoint 2 (-superSlope γ) = (γ : EReal) :=
  endpoint_eq (neg_pos.mpr (superSlope_neg hγ)) (zero_lt_one.trans_le hγ)
    (by rw [mul_neg, ← sub_eq_add_neg, superSlope_eqn hγ])

theorem endpoint_expl (hγ : 0 < γ) : endpoint (-2) (explSlope γ) = (γ : EReal) :=
  endpoint_eq (explSlope_pos hγ.le) hγ (by rw [neg_mul, ← sub_eq_add_neg, explSlope_eqn hγ.le])

private theorem tailInf_eq (ha : 0 ≤ a) (h : a ≤ u) :
    tailInf (swing a u) = swing a u := by
  funext j
  have hl (k : ℕ) := mono ha h (Nat.le_add_right j k)
  exact le_antisymm (ciInf_le (f := fun k => swing a u (j+k)) ⟨_, forall_mem_range.mpr hl⟩ 0)
    (le_ciInf hl)

end Swing

/-! ### Schedule recipes for finite lower power -/

private theorem nc_super (hγ : 1 ≤ γ) (hn : NCConst γ) : NCConst (-superSlope γ) := by
  intro _ C
  have := hn C
  have hp : 0 < 3 * γ - 2 := by linarith only [hγ]
  rw [superSlope, neg_neg]
  exact RunsR.div (by nc) (by nc) (Guarded.const (norm_pos_iff.mpr hp.ne'))

private theorem nc_expl (hγ : 0 < γ) (hn : NCConst γ) : NCConst (explSlope γ) := by
  intro _ C
  have := hn C
  have hp : 0 < 3 * γ + 2 := by positivity
  exact RunsR.div (by nc) (by nc) (Guarded.const (norm_pos_iff.mpr hp.ne'))

open Swing

private def upperRate (l : Law) (r γ u a : ℝ) : Prop :=
  l.lower = (γ : EReal) ∧ l.upper = endpoint r a ∧
    ∀ D s F, (a = u → D =Θ[F] (fun t => s t ^ γ)) → l.Rate D s F

private theorem upper_finite {δ r u a : ℝ} (he : endpoint r a = (δ : EReal))
    (h : γ = δ → a = u) : upperRate (.finite γ δ) r γ u a :=
  ⟨rfl, he.symm, fun _ _ _ ht he => ht (h he)⟩

private theorem upper_unbounded {r u : ℝ} : upperRate (.unbounded γ) r γ u 0 :=
  ⟨rfl, (endpoint_zero r).symm, fun _ _ _ _ => trivial⟩

private theorem recipe_super {l : Law} {a : ℝ} (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ superInterior n d)
    (ha : 0 ≤ a) (h : a ≤ -superSlope γ) (hm : -a ∈ slopes n d)
    (hs : Soft m z (-swing a (-superSlope γ)))
    (hr : upperRate l 2 γ (-superSlope γ) a) :
    Target m z (d := d) (fun s x => m.Super s x ∧ l.Holds m s x) := by
  have hγ := (one_lt_of_superInterior hi).le
  let u := -superSlope γ
  have he : -u = superSlope γ := neg_neg _
  have hu : -u ∈ slopes n d := he.symm ▸ superSlope_mem hd hi
  refine Target.of_ideal (S := -swing a u) hs
    (by rw [Pi.neg_apply, Swing.zero, neg_zero]) hu hm ?_ ?_
  · intro j
    have e : step (-swing a u) j = -step (swing a u) j :=
      (neg_sub' _ _).symm
    exact e.symm ▸ ⟨neg_le_neg (steps h j).2, neg_le_neg (steps h j).1⟩
  · intro _ _ _ _ ht
    obtain ⟨hs, hp⟩ := ht.powers_super (fun _ _ hij => neg_le_neg (mono ha h hij))
    rw [neg_neg] at hp
    have hpos (v) (hv : v ∈ Icc a u) : 0 < 1 + 2 * v := by
      have := ha.trans hv.1
      positivity
    obtain ⟨h₁, h₂⟩ := powers h hpos (fun _ => by rw [Pi.neg_apply, mul_neg, neg_neg]) hp
    refine ⟨hs, h₁.trans ((endpoint_super hγ).trans hr.1.symm), h₂.trans hr.2.1.symm,
      hr.2.2 _ _ _ (fun e => ?_)⟩
    exact ht.theta_super hs.2.1 (fun j => by rw [Pi.neg_apply, show a = u from e, same,
      ← neg_mul, he]) (superSlope_neg hγ) (superSlope_eqn hγ)

private theorem recipe_expl {l : Law} {a : ℝ} (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ explInterior n d)
    (ha : 0 ≤ a) (h : a ≤ explSlope γ) (hm : a ∈ slopes n d)
    (hs : Soft m z (swing a (explSlope γ)))
    (hr : upperRate l (-2) γ (explSlope γ) a) :
    Target m z (d := d) (fun s x => m.Explosive s x ∧ l.Holds m s x) := by
  have hγ := pos_of_explInterior hi
  have hu := explSlope_mem hd hi
  refine Target.of_ideal hs Swing.zero hm hu (steps h) ?_
  intro _ _ _ _ ht
  obtain ⟨hx, hp⟩ := ht.powers_exp (rapid ha h (explSlope_pos hγ.le))
  rw [Swing.tailInf_eq ha h] at hp
  have hpos (v) (hv : v ∈ Icc a (explSlope γ)) : 0 < 1 + -2 * v := by
    linear_combination 2 * (hv.2.trans_lt hu.2.1)
  obtain ⟨h₁, h₂⟩ := powers h hpos (fun _ => by rw [neg_mul]) hp
  refine ⟨hx, h₁.trans ((endpoint_expl hγ).trans hr.1.symm), h₂.trans hr.2.1.symm,
    hr.2.2 _ _ _ (fun e => ?_)⟩
  exact ht.theta_expl hx.2.1 (fun _ => by rw [e, same]) (explSlope_eqn hγ.le)

theorem build_finite_super {δ : ℝ} (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ superInterior n d) (hj : δ ∈ superInterior n d) (h : γ ≤ δ)
    (hne : NCConst γ) (hna : NCConst δ) : BuildSuper n d (.finite γ δ) := by
  intro m z
  have hγ := (one_lt_of_superInterior hi).le
  have hδ := hγ.trans h
  refine recipe_super hd hi (neg_nonneg.mpr (superSlope_neg hδ).le) (neg_le_neg ?_) ?_
    (soft_nc (runs (nc_super hδ hna) (nc_super hγ hne)).neg)
    (upper_finite (endpoint_super hδ) (fun e => by rw [e]))
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (superSlope_lt hγ h).le
  · rw [neg_neg]; exact superSlope_mem hd hj

theorem build_unbounded_super (hd : d = 2 ∨ d = 3) (hn : 6 ≤ n)
    (hi : γ ∈ superInterior n d) (hne : NCConst γ) : BuildSuper n d (.unbounded γ) :=
  have hγ := (one_lt_of_superInterior hi).le
  fun _ _ => recipe_super hd hi le_rfl (neg_nonneg.mpr (superSlope_neg hγ).le)
    (by rw [neg_zero]; exact zero_mem_slopes hn hd)
    (soft_nc (runs (fun _ _ => RunsR.zero) (nc_super hγ hne)).neg) upper_unbounded

theorem build_finite_expl {δ : ℝ} (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ explInterior n d) (hj : δ ∈ explInterior n d) (h : γ ≤ δ)
    (hne : NCConst γ) (hna : NCConst δ) : BuildExpl n d (.finite γ δ) := by
  intro m z
  have hγ := pos_of_explInterior hi
  have hδ := hγ.trans_le h
  refine recipe_expl hd hi (explSlope_pos hδ.le).le ?_ (explSlope_mem hd hj)
    (soft_nc (runs (nc_expl hδ hna) (nc_expl hγ hne)))
    (upper_finite (endpoint_expl hδ) (fun e => by rw [e]))
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (explSlope_lt hγ.le h).le

theorem build_unbounded_expl (hd : d = 2 ∨ d = 3) (hn : 6 ≤ n)
    (hi : γ ∈ explInterior n d) (hne : NCConst γ) : BuildExpl n d (.unbounded γ) :=
  have hγ := pos_of_explInterior hi
  fun _ _ => recipe_expl hd hi le_rfl (explSlope_pos hγ.le).le (zero_mem_slopes hn hd)
    (soft_nc (runs (fun _ _ => RunsR.zero) (nc_expl hγ hne))) upper_unbounded

/-- Power laws via approximate profiles (in particular via `ApproxChat.soft`). -/
theorem Target.super_linear (hd : d = 2 ∨ d = 3) (hi : γ ∈ superInterior n d)
    (hs : Soft m z (fun j => superSlope γ * j)) :
    Target m z (d := d) (fun s x => m.Super s x ∧ (Law.finite γ γ).Holds m s x) := by
  have hγ := (one_lt_of_superInterior hi).le
  refine recipe_super hd hi (neg_nonneg.mpr (superSlope_neg hγ).le) le_rfl
    (by rw [neg_neg]; exact superSlope_mem hd hi) ?_
    (upper_finite (endpoint_super hγ) fun _ => rfl)
  convert hs using 1
  ext j
  rw [Pi.neg_apply, same, neg_mul, neg_neg]

theorem Target.expl_linear (hd : d = 2 ∨ d = 3) (hi : γ ∈ explInterior n d)
    (hs : Soft m z (fun j => explSlope γ * j)) :
    Target m z (d := d) (fun s x => m.Explosive s x ∧ (Law.finite γ γ).Holds m s x) := by
  have hγ := pos_of_explInterior hi
  refine recipe_expl hd hi (explSlope_pos hγ.le).le le_rfl (explSlope_mem hd hi) ?_
    (upper_finite (endpoint_expl hγ) fun _ => rfl)
  convert hs using 1
  exact funext same

/-!
## Power laws from computable approximations

Linear height for a slope obtained from a Light constant. We approximate
the cumulative height as in the manuscript, losing h bits of precision,
where h is chosen late to meet the rate/depth requirement.

Here's a convenient way to write that interpolation. At j use the sum
on [j,2j) of slope estimates; each estimate on [2^s,2^(s+1)) uses
precision max(K,s−h). Thus at dyadic j we use j times a single estimate;
between dyadic knots the step is constant. We don't need exact interpolation
properties, just

* a step uses only three estimates, so has small error if K is large,
* each estimate in the sum has error O(1/j) so the height error is O(1).

This approximate profile is then dithered as before.
-/

namespace Interpolation

private def Approx (c : ℝ) : Prop :=
  ∃ (r : ℝ) (q : ℕ → ℝ), 0 ≤ r ∧ RunsQ (.rate r) lightCtx q ∧
    ∀ k, |c - q k| ≤ 3 / (2 : ℝ)^k

private theorem Approx.neg (hc : Approx c) : Approx (-c) := by
  obtain ⟨_, _, hr, hq, he⟩ := hc
  exact ⟨_, _, hr, hq.neg, fun k => by rw [neg_sub_neg, abs_sub_comm]; exact he k⟩

private theorem approx_slope (h : Light γ) (a : ℚ) (hγ : 1 ≤ 3 * γ + (a : ℝ)) :
    Approx (1 / (3 * γ + a)) := by
  obtain ⟨r, q, hq, he⟩ := h
  let D (y : ℝ) := max (3 * y + (a:ℝ)) 1
  have hD y : 1 ≤ D y := le_max_right ..
  have hp y := zero_lt_one.trans_le (hD y)
  have hd : RunsQ (.rate r) lightCtx (fun k => (D (q k))⁻¹) := by unfold D; nc
  refine ⟨_, _, le_max_left 0 r, hd.rate_mono (le_max_right ..), fun k => ?_⟩
  rw [one_div, ← show D γ = _ from max_eq_left hγ, abs_sub_comm,
      inv_sub_inv (hp _).ne' (hp _).ne', abs_div]
  have hd := one_le_mul_of_one_le_of_one_le (hD (q k)) (hD γ)
  refine (div_le_self (abs_nonneg _) (hd.trans (le_abs_self _))).trans ?_
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
      div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (he _) (by norm_num)

/-! ### The precision to use -/

private def bits (K h j : ℕ) : ℕ :=
  max K (Nat.log 2 j - h)

private theorem bits_lower (K h j) :
    j < 2 ^ (h+1) * 2 ^ bits K h j := by
  rw [← pow_add]
  exact (Nat.lt_pow_succ_log_self one_lt_two j).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))

private theorem bits_upper (K h j) :
    (2 : ℝ) ^ bits K h j ≤ 2 ^ K + j / (2:ℝ) ^ h := by
  unfold bits
  by_cases he : Nat.log 2 j - h ≤ K
  · rw [max_eq_left he]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right (Nat.le_of_not_ge he)]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    exact_mod_cast Nat.pow_log_le_self 2 (show j ≠ 0 by rintro rfl; simp at he)

variable {r : ℝ} {q : ℕ → ℝ} {α : Type} {C : Ctx α} {j : α → ℕ}

private theorem query (hr : 0 ≤ r) (hq : RunsQ (.rate r) lightCtx q)
    (K h I) (hj : Runs .nc C j)
    (hb : ∀ᶠ a in C.l, j a ≤ 2 * ((I+1) * C.n a + 1)) :
    RunsQ (.rate (r * (2 * ((I:ℝ)+1) / 2^h))) C (fun a => q (bits K h (j a))) := by
  let k a := bits K h (j a)
  have ht : Tendsto k C.l lightCtx.l := tendsto_top
  have hn : Runs .nc C (fun a => 2 ^ k a) := by
    have : C.Poly j := (show C.Poly (fun a => 2 * ((I+1) * C.n a + 1)) by nc).mono hb
    have : C.Poly (fun a => Nat.log 2 (j a) - h) := this.mono (Eventually.of_forall fun _ =>
      (Nat.sub_le ..).trans (Nat.log_le_self ..))
    unfold k bits
    nc
  obtain ⟨_, hq, he⟩ := hq
  refine ⟨_, (hq.rate_feed ht ?_ hn.up (Runs.const _) hr (le_refl 0)).rate_mono
    (le_of_eq (zero_add _)), ht.eventually he⟩
  intro ε hε
  refine ⟨2 ^ K + 2 / 2 ^ h, ?_⟩
  filter_upwards [hb] with a ha
  change ((2 ^ k a : ℕ):ℝ) ≤ _
  push_cast
  have ha : (j a : ℝ) ≤ 2 * (((I:ℝ)+1) * C.n a + 1) := by exact_mod_cast ha
  refine (bits_upper ..).trans ?_
  linear_combination ha / 2 ^ h + mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (C.n a))

/-! ### Interpolation -/

private def grid (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, f (j+i)

private theorem step_grid (f : ℕ → ℝ) (j) :
    step (grid f) j = f (2*j+1) + f (2*j) - f j := by
  have e j : grid f j = (∑ i ∈ Finset.range (2*j), f i) - ∑ i ∈ Finset.range j, f i := by
    rw [two_mul, Finset.sum_range_add, add_sub_cancel_left]
    rfl
  rw [step, e, e, mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  ring

private theorem grid_low (hr : 0 ≤ r) (hq : RunsQ (.rate r) lightCtx q) (K I) :
    ∃ h, LowQ m {z} I (fun _ _ => grid (fun j => q (bits K h j))) := by
  have hlim : Tendsto (fun h : ℕ => r * (2 * ((I:ℝ)+1) / 2^h)) atTop (𝓝 0) := by
    simp only [← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨h, hh⟩ := (hlim.eventually (ge_mem_nhds (show 0 < ((I:ℝ)+1)⁻¹ by positivity))).exists
  refine ⟨h, 0, ?_⟩
  intro _ _ _ _ j _ hj _ hb
  refine RunsQ.sum_range hj.runs.up hj.poly ?_
  intro _ _ _ e i hi hi'
  refine (query hr hq K h I ((hj.runs.lift e).add hi) ?_).rate_mono hh
  filter_upwards [e.tendsto.eventually hb, hi'] with a ha ha'
  rw [e.n] at ha
  omega

private theorem Approx.soft (hc : Approx c) : Soft m z (fun j => c * j) := by
  obtain ⟨_, q, hr, hq, he⟩ := hc
  intro δ hδ I
  have hlim : Tendsto (fun k : ℕ => (3:ℝ) / 2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (ge_mem_nhds (show 0 < δ / 3 by positivity)))
  obtain ⟨h, hg⟩ := grid_low (m := m) (z := z) hr hq K I
  let f j := q (bits K h j)
  refine ⟨fun _ => grid f, 3 * 2^(h+1), hg, fun _ _ => ⟨fun j => ?_, fun j => ?_⟩⟩
  · have close j : |c - f j| ≤ δ / 3 := (he _).trans (hK _ (le_max_left ..))
    rw [step_grid, step, Nat.cast_add, Nat.cast_one, abs_le]
    constructor
    · linear_combination (abs_le.mp (close (2*j))).2 + (abs_le.mp (close (2*j+1))).2 +
        (abs_le.mp (close j)).1
    · linear_combination (abs_le.mp (close (2*j))).1 + (abs_le.mp (close (2*j+1))).1 +
        (abs_le.mp (close j)).2
  · have close i : |c - f (j+i)| ≤ 3 * 2^(h+1) / (j+1) := by
      refine (he _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      rw [mul_assoc]
      gcongr
      exact_mod_cast (Nat.le_add_right j i).trans_lt (bits_lower K h _)
    have := (Finset.abs_sum_le_sum_abs (fun i => c - f (j+i)) (Finset.range j)).trans
      (Finset.sum_le_sum fun i _ => close i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul, mul_comm _ c] at this
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end Interpolation

open Interpolation

theorem build_light_super (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ superInterior n d) (hne : Light γ) : BuildSuper n d (.finite γ γ) := by
  have hγ := (one_lt_of_superInterior hi).le
  have hc : Approx (superSlope γ) := by
    simpa [superSlope, sub_eq_add_neg] using
      (approx_slope hne (-2) (by push_cast; linarith only [hγ])).neg
  exact fun _ _ => Target.super_linear hd hi hc.soft

theorem build_light_expl (hd : d = 2 ∨ d = 3)
    (hi : γ ∈ explInterior n d) (hne : Light γ) : BuildExpl n d (.finite γ γ) := by
  have hγ := pos_of_explInterior hi
  have hc : Approx (explSlope γ) := by
    simpa [explSlope] using approx_slope hne 2 (by push_cast; linarith only [hγ])
  exact fun _ _ => Target.expl_linear hd hi hc.soft

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates
