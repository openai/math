module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Alternating
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCConst.Algebraic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Designing rates — main results

The through-end laws in Paper I Theorem B, from the positive-volume
construction. Here we finish designing the schedules
with stretched (including doubly exponential) growth: existence of two-level
patterns with the required accuracy and computational cost.

* `anomalousStrong`: `AnomalousStrong` from `PaletteBlocks`
-/

noncomputable section

/-!
## Reading stretched and doubly exponential laws

Use groups of consecutive blocks [r²,(r+1)²). For stretched exponent β, target
elapsed time proportional asymptotically to r^(2/β) (or target remaining time
proportional to its reciprocal). For the doubly exponential law, target log r.
We need some positive asymptotic coefficient but not a particular one. So we
only need to match group durations to an asymptotic power of r; in particular
we needn't tune any coefficients in the construction.

`Pulse`: group-average block duration asymptotic to a constant times r^a,
and mild control on change in height per group. Stolz gives the desired time
asymptotics. And log diameter reads as a constant times r². We deduce the
required laws of Theorem B.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Square

open Filter Real Set
open scoped Topology

def len (r : ℕ) : ℕ := 2*r+1

def group (f : ℕ → ℝ) (r : ℕ) : ℝ := f (r^2)

def target (a : ℝ) (r : ℕ) : ℝ := (len r : ℝ) * (r : ℝ)^a

def Hits (a : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ c, 0 < c ∧ Tendsto (fun r => step f r / target a r) atTop (𝓝 c)

structure Pulse (a : ℝ) (S t : ℕ → ℝ) : Prop where
  speed : Hits a (group t)
  bounded : ∃ C, ∀ r, |step (group S) r| ≤ C

theorem len_pos (r) : 0 < len r := Nat.succ_pos _

theorem sq_succ (r : ℕ) : (r+1)^2 = r^2 + len r := by unfold len; ring

theorem len_top : Tendsto len atTop atTop :=
  tendsto_atTop_mono (f := id) (fun i => by unfold id len; omega) tendsto_id

variable {a : ℝ} {g f : ℕ → ℝ}

theorem target_pos (a : ℝ) {r} (hr : 0 < r) : 0 < target a r :=
  mul_pos (Nat.cast_pos.mpr (len_pos r)) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _)

private theorem Hits.pos (hg : Hits a g) : ∀ᶠ r in atTop, 0 < step g r := by
  obtain ⟨_, hc, h⟩ := hg
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_nhds hc)] with r hr he
  exact (div_pos_iff_of_pos_right (target_pos _ hr)).mp he

private theorem Hits.ratio (hf : Hits a f) (hg : Hits a g) :
    ∃ c, 0 < c ∧ Tendsto (fun r => step f r / step g r) atTop (𝓝 c) := by
  obtain ⟨_, hc, hf⟩ := hf
  obtain ⟨_, hd, hg⟩ := hg
  refine ⟨_, div_pos hc hd, (hf.div hg hd.ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact div_div_div_cancel_right₀ (target_pos a hr).ne' _ _

/-! ### Calibrating power and log profiles -/

private theorem rel_succ :
    Tendsto (fun r : ℕ => ((r+1 : ℕ) : ℝ) / r) atTop (𝓝 1) := by
  simpa only [inv_one, inv_div, Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero

private theorem calibrate {p c : ℝ} {φ : ℝ → ℝ} (hd : HasDerivAt φ c 1)
    (h : ∀ r, (0 : ℝ) < (r : ℕ) →
      step g r / (r : ℝ)^p = φ (((r+1 : ℕ) : ℝ) / r) - φ 1) :
    Tendsto (fun r => step g r / target (p-2) r) atTop (𝓝 (c/2)) := by
  let y (r : ℕ) := ((r+1 : ℕ) : ℝ) / r
  have hy (r : ℕ) (hr : (0 : ℝ) < r) : y r - 1 = 1 / (r : ℝ) := by
    unfold y
    rw [div_sub' hr.ne', mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hpos := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hne : Tendsto y atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨rel_succ, hpos.mono fun r hr => ?_⟩
    exact sub_ne_zero.mp (hy r hr ▸ (one_div_pos.mpr hr).ne')
  have hlen : Tendsto (fun r => (len r : ℝ) / r) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    refine (rel_succ.add_const 1).congr' (hpos.mono fun r hr => ?_)
    dsimp only
    symm
    rw [show len r = r+1+r by unfold len; omega, Nat.cast_add, add_div, div_self hr.ne']
  refine ((hd.tendsto_slope.comp hne).div hlen two_ne_zero).congr' ?_
  filter_upwards [hpos] with r hr
  change _root_.slope φ 1 (y r) / _ = _
  rw [slope_def_field, hy r hr]
  unfold y
  rw [← h r hr, target, Real.rpow_sub hr, Real.rpow_two, div_div, div_div]
  congr 1
  ring

private def pow (p : ℝ) (r : ℕ) := (r : ℝ)^p

private theorem calibrate_pow (p : ℝ) :
    Tendsto (fun r => step (pow p) r / target (p-2) r) atTop (𝓝 (p/2)) := by
  have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd
  refine calibrate hd (fun r hr => ?_)
  rw [step, pow, pow, sub_div, div_self (Real.rpow_pos_of_pos hr p).ne', Real.one_rpow,
    div_rpow (Nat.cast_nonneg _) hr.le]

private theorem hits_pow {p : ℝ} (hp : 0 < p) : Hits (p-2) (pow p) :=
  ⟨_, half_pos hp, calibrate_pow _⟩

private theorem hits_pow_inv {p : ℝ} (hp : 0 < p) :
    Hits (-p-2) (-(pow p)⁻¹) := by
  have he : (pow p)⁻¹ = pow (-p) := funext fun r => (Real.rpow_neg (Nat.cast_nonneg _) p).symm
  rw [he]
  refine ⟨_, neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hp) zero_lt_two),
    (calibrate_pow (-p)).neg.congr (fun r => ?_)⟩
  simp only [step, Pi.neg_apply, ← neg_div, neg_sub']

private theorem hits_log : Hits (-2) (fun r => log r) := by
  rw [← zero_sub]
  have hd := Real.hasDerivAt_log one_ne_zero
  rw [inv_one] at hd
  refine ⟨_, half_pos zero_lt_one, calibrate hd fun r hr => ?_⟩
  rw [Real.rpow_zero, div_one, log_div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hr.ne',
    log_one, sub_zero]
  rfl

private structure Slow (g : ℕ → ℝ) : Prop where
  top : Tendsto g atTop atTop
  slow : Tendsto (fun r => g (r+1) / g r) atTop (𝓝 1)

private theorem Slow.pos (hg : Slow g) : ∀ᶠ r in atTop, 0 < g r :=
  hg.top.eventually (eventually_gt_atTop 0)

private theorem slow_pow {p : ℝ} (hp : 0 < p) : Slow (pow p) := by
  refine ⟨(tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop, ?_⟩
  simpa only [pow, div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.one_rpow] using
    rel_succ.rpow_const (p := p) (Or.inl one_ne_zero)

private theorem slow_log : Slow (fun r => log r) := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ht, ?_⟩
  have h := ((rel_succ.log one_ne_zero).div_atTop ht).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with r hr
  change log (_ / _) / log r + 1 = _
  rw [log_div (by positivity) (zero_lt_one.trans hr).ne', sub_div, div_self (log_pos hr).ne',
    sub_add_cancel]

/-! ### Stolz for vanishing differences -/

private theorem step_bounds {c lo hi : ℝ} (hp : ∀ᶠ r in atTop, 0 < step g r)
    (h : Tendsto (fun r => step f r / step g r) atTop (𝓝 c)) (hl : lo < c) (hu : c < hi) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      lo * (g j - g i) ≤ f j - f i ∧ f j - f i ≤ hi * (g j - g i) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hp.and (h.eventually (Icc_mem_nhds hl hu)))
  refine (eventually_ge_atTop k).mono fun i hi' => (eventually_ge_atTop i).mono fun j hj => ?_
  rw [← Finset.sum_Ico_sub g hj, ← Finset.sum_Ico_sub f hj, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hp, hl, _⟩ := hk _ (hi'.trans (Finset.mem_Ico.mp hr).1)
    exact (le_div_iff₀ hp).mp hl
  · refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hp, _, hu⟩ := hk _ (hi'.trans (Finset.mem_Ico.mp hr).1)
    exact (div_le_iff₀ hp).mp hu

private theorem not_unbounded {c G : ℝ} (hp : ∀ᶠ r in atTop, 0 < step g r)
    (h : Tendsto (fun r => step f r / step g r) atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 G)) :
    ¬ Tendsto f atTop atTop := by
  obtain ⟨i, hi⟩ := (step_bounds hp h (sub_one_lt c) (lt_add_one c)).exists
  intro hf
  have ht := ((hg.sub_const (g i)).const_mul (c+1)).add_const (f i)
  exact not_tendsto_atTop_of_tendsto_nhds ht
    (tendsto_atTop_mono' _ (hi.mono fun _ h => sub_le_iff_le_add.mp h.2) hf)

private theorem vanish {c F G : ℝ} (hp : ∀ᶠ r in atTop, 0 < step g r)
    (h : Tendsto (fun r => step f r / step g r) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hlt : ∀ᶠ r in atTop, g r < G) :
    Tendsto (fun r => (F - f r) / (G - g r)) atTop (𝓝 c) := by
  have hb lo hi (hl : lo < c) (hu : c < hi) :
      ∀ᶠ i in atTop, (F - f i) / (G - g i) ∈ Icc lo hi := by
    filter_upwards [hlt, step_bounds hp h hl hu] with i hlt hi'
    have hp := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hp).mpr (le_of_tendsto_of_tendsto
        ((hg.sub_const _).const_mul _) (hf.sub_const _) (hi'.mono fun _ => And.left)),
      (div_le_iff₀ hp).mpr (le_of_tendsto_of_tendsto
        (hf.sub_const _) ((hg.sub_const _).const_mul _) (hi'.mono fun _ => And.right))⟩
  rw [tendsto_order]
  constructor
  · intro _ hl
    obtain ⟨_, hl, hl'⟩ := exists_between hl
    exact (hb _ _ hl' (lt_add_one _)).mono fun _ h => hl.trans_le h.1
  · intro _ hu
    obtain ⟨_, hu', hu⟩ := exists_between hu
    exact (hb _ _ (sub_one_lt _) hu').mono fun _ h => h.2.trans_lt hu

/-! ### Interpolation from square-index readings -/

private theorem Slow.interpolate {α : Type} {l : Filter α} {z : α → ℕ} {U : α → ℝ} {c : ℝ}
    (hg : Slow g) (hz : Tendsto z l atTop)
    (h : Tendsto (fun r => f r / g r) atTop (𝓝 c))
    (hU : ∀ᶠ x in l, U x ∈ Icc (f (z x)) (f (z x + 1))) :
    Tendsto (fun x => U x / g (z x)) l (𝓝 c) := by
  have h' : Tendsto (fun r => f (r+1) / g r) atTop (𝓝 c) := by
    have ht := (h.comp (tendsto_add_atTop_nat 1)).mul hg.slow
    rw [mul_one] at ht
    refine ht.congr' (((tendsto_add_atTop_nat 1).eventually hg.pos).mono fun r hr => ?_)
    exact div_mul_div_cancel₀ hr.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp hz) (h'.comp hz) ?_ ?_
  · filter_upwards [hz.eventually hg.pos, hU] with x hx hU
    exact div_le_div_of_nonneg_right hU.1 hx.le
  · filter_upwards [hz.eventually hg.pos, hU] with x hx hU
    exact div_le_div_of_nonneg_right hU.2 hx.le

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}
variable {b : ℝ} {S t : ℕ → ℝ}

private def index (t : ℕ → ℝ) (u : ℝ) := (idx t u).sqrt

private theorem index_top (h : Reads m s x b S t) :
    Tendsto (index t) ((m.vf d).endFilter s x) atTop :=
  tendsto_atTop.2 fun _ => (h.tendsto_idx.eventually (eventually_ge_atTop _)).mono fun _ =>
    Nat.le_sqrt.mpr

private theorem sqrt_bound (j : ℕ) : j + 1 ≤ (j.sqrt+1)^2 := by
  rw [sq]
  exact Nat.lt_succ_sqrt j

private theorem scale_bounds (h : Reads m s x b S t) :
    ∀ᶠ u in (m.vf d).endFilter s x,
      m.endScale s x u ∈ Icc (m.endScale s x (group t (index t u)))
        (m.endScale s x (group t (index t u+1))) := by
  filter_upwards [h.block] with u hu
  have hl : group t (index t u) ≤ u :=
    (h.strictMono.monotone (Nat.sqrt_le' _)).trans hu.1
  have hh : u ≤ group t (index t u+1) :=
    hu.2.trans (h.strictMono.monotone (sqrt_bound _))
  unfold Mass.endScale
  split
  · exact ⟨hl, hh⟩
  · rename_i ht
    have hb := h.cut_lt ht ((index t u+1)^2)
    simp only [← one_div]
    exact ⟨one_div_le_one_div_of_le (sub_pos.mpr (hh.trans_lt hb)) (sub_le_sub_left hl _),
      one_div_le_one_div_of_le (sub_pos.mpr hb) (sub_le_sub_left hh _)⟩

/-! ### Time readings -/

private def Scale (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d)
    (t g : ℕ → ℝ) : Prop :=
  ∃ c, 0 < c ∧ Tendsto (fun u => m.endScale s x u / g (index t u))
    ((m.vf d).endFilter s x) (𝓝 c)

private theorem sq_top : Tendsto (fun r : ℕ => r^2) atTop atTop :=
  tendsto_pow_atTop two_ne_zero

private theorem scale_super (h : Reads m s x b S t) (hp : Pulse a S t)
    (hg : Slow g) (hs : Hits a g) :
    m.Super s x ∧ Scale m s x t g := by
  obtain ⟨c, hc, hr⟩ := hp.speed.ratio hs
  have ht := stolz hg.top hs.pos hr
  have hT : Tendsto (group t) atTop atTop := by
    refine (ht.pos_mul_atTop hc hg.top).congr' ?_
    exact hg.pos.mono fun _ hx => div_mul_cancel₀ _ hx.ne'
  have hsum : ¬Summable (weight b S) := fun he => not_tendsto_atTop_of_tendsto_nhds
    ((h.tendsto_finite (h.finite_iff.mpr he)).comp sq_top) hT
  refine ⟨h.super hsum, c, hc,
    hg.interpolate (index_top h) (f := fun r => m.endScale s x (group t r)) ?_ (scale_bounds h)⟩
  simpa only [Mass.endScale, ite_eq_left (h.life_top hsum)] using ht

private theorem scale_expl (h : Reads m s x b S t) (hp : Pulse a S t)
    (hg : Slow g) (hs : Hits a (-g⁻¹)) :
    m.Explosive s x ∧ Scale m s x t g := by
  obtain ⟨_, hc, hr⟩ := hp.speed.ratio hs
  have he : Tendsto (-g⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact hg.top.inv_tendsto_atTop.neg
  have ht : (m.vf d).life s x ≠ ⊤ := fun ht =>
    not_unbounded hs.pos hr he ((h.tendsto_top ht).comp sq_top)
  have hv := vanish hs.pos hr ((h.tendsto_finite ht).comp sq_top) he
    (hg.pos.mono fun _ hx => neg_neg_of_pos (inv_pos.mpr hx))
  refine ⟨h.explosive (h.finite_iff.mp ht), _, inv_pos.mpr hc,
    hg.interpolate (index_top h) (f := fun r => m.endScale s x (group t r)) ?_ (scale_bounds h)⟩
  refine (hv.inv₀ hc.ne').congr fun r => ?_
  rw [Mass.endScale, ite_eq_right ht, Pi.neg_apply, Pi.inv_apply, zero_sub, neg_neg, inv_div,
    div_eq_mul_inv, div_eq_mul_inv, mul_comm]

/-! ### Diameter readings -/

private def count (r : ℕ) : ℝ := (r : ℝ) ^ 2

private theorem slow_count : Slow count := by
  have e : count = pow 2 := funext fun _ => (Real.rpow_two _).symm
  rw [e]
  exact slow_pow zero_lt_two

theorem bounded_div {α : Type} {l : Filter α} {U V : α → ℝ} {C : ℝ}
    (hu : ∀ᶠ i in l, |U i| ≤ C) (hv : Tendsto V l atTop) :
    Tendsto (fun i => U i / V i) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hv)
  filter_upwards [hu, hv.eventually (eventually_gt_atTop 0)] with i hu hv
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hv]
  exact div_le_div_of_nonneg_right hu hv.le

private theorem height_ratio (hp : Pulse a S t) :
    Tendsto (fun r => group S r / count r) atTop (𝓝 0) := by
  have ht : Tendsto (step count) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.comp len_top).congr fun r => ?_
    rw [step, count, count, ← Nat.cast_pow, sq_succ, Nat.cast_add, Nat.cast_pow,
      add_sub_cancel_left]
    rfl
  obtain ⟨_, hb⟩ := hp.bounded
  exact stolz slow_count.top (ht.eventually (eventually_gt_atTop 0))
    (bounded_div (Eventually.of_forall hb) ht)

private theorem span_ratio (hp : Pulse a S t) (b : ℝ) :
    Tendsto (fun r => log (spanD b S (r^2)) / count r) atTop (𝓝 (pitch b / 3)) := by
  have ht := (((height_ratio hp).const_mul 2).const_sub 1).const_mul (pitch b / 3)
  rw [mul_zero, sub_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [slow_count.pos] with r hr
  rw [log_spanD, base, Nat.cast_pow, ← count, mul_div_assoc, sub_div,
    div_self hr.ne', mul_div_assoc, group]

private theorem diameter_ratio (h : Reads m s x b S t) (hp : Pulse a S t) :
    Tendsto (fun u => log (m.endDiam s x u) / count (index t u))
      ((m.vf d).endFilter s x) (𝓝 (pitch b / 3)) := by
  have hz := index_top h
  have hm : Monotone (fun j => log (spanD b S j)) :=
    fun _ _ hj => log_le_log (spanD_pos ..) (h.spanD_strictMono.monotone hj)
  have hs := slow_count.interpolate hz (f := fun r => log (spanD b S (r^2)))
    (U := fun u => log (spanD b S (idx t u))) (span_ratio hp b)
    (Eventually.of_forall fun u => ⟨hm (Nat.sqrt_le' _), hm (Nat.le_of_succ_le (sqrt_bound _))⟩)
  obtain ⟨_, hc⟩ := h.log_close
  have ht := (bounded_div hc (slow_count.top.comp hz)).add hs
  simpa only [Function.comp_apply, sub_div, sub_add_cancel, zero_add] using ht

/-! ### Rate conclusions -/

private theorem powers {R : ℝ → ℝ} {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hr : Tendsto (fun u => R u / m.endScale s x u ^ β) ((m.vf d).endFilter s x) (𝓝 c))
    (hlo : ∀ᶠ u in (m.vf d).endFilter s x, R u ≤ log (m.endDiam s x u)) :
    m.lowerPower s x = ⊤ ∧ m.upperPower s x = ⊤ := by
  have : ((m.vf d).endFilter s x).NeBot := by
    unfold VF.endFilter endFilter
    split <;> infer_instance
  have hg := m.endScale_tendsto s x
  have hp := hg.eventually (eventually_gt_atTop 1)
  have hv : Tendsto (fun u => log (m.endScale s x u) / m.endScale s x u ^ β)
      ((m.vf d).endFilter s x) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp hg,
      hp.mono fun _ hu => div_pos (log_pos hu)
        (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _)⟩
  have ht : Tendsto (m.power s x) ((m.vf d).endFilter s x) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hr.pos_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hv))
    filter_upwards [hlo, hp] with u hlo hu
    rw [Function.comp_apply, inv_div, div_mul_div_cancel₀
      (Real.rpow_pos_of_pos (zero_lt_one.trans hu) β).ne']
    exact div_le_div_of_nonneg_right hlo (log_pos hu).le
  have he := EReal.tendsto_coe_atTop.comp ht
  exact ⟨he.liminf_eq, he.limsup_eq⟩

variable {β : ℝ}

private theorem stretched (h : Reads m s x b S t) (hp : Pulse a S t)
    (hβ : 0 < β) (hs : Scale m s x t (pow (2/β))) : (Law.stretched β).Holds m s x := by
  obtain ⟨c, hc, ht⟩ := hs
  have hc' := Real.rpow_pos_of_pos hc β
  have hk := div_pos (div_pos (pitch_pos h.pos) (by norm_num : (0:ℝ) < 3)) hc'
  have hr : Tendsto (fun u => log (m.endDiam s x u) / m.endScale s x u ^ β)
      ((m.vf d).endFilter s x) (𝓝 (pitch b / 3 / c^β)) := by
    refine ((diameter_ratio h hp).div (ht.rpow_const (Or.inl hc.ne')) hc'.ne').congr' ?_
    filter_upwards [index_top h |>.eventually slow_count.pos,
      (m.endScale_tendsto s x).eventually (eventually_ge_atTop 0)] with u hu he
    change _ / ((_ / pow (2/β) _) ^ β) = _
    rw [pow, div_rpow he (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hβ.ne', Real.rpow_two]
    exact div_div_div_cancel_right₀ hu.ne' _ _
  obtain ⟨h₁, h₂⟩ := powers (m := m) (s := s) (x := x) (R := fun u => log (m.endDiam s x u))
    hβ hk hr (Eventually.of_forall fun _ => le_rfl)
  exact ⟨h₁, h₂, _, hk, hr⟩

theorem super_stretched (hβ : 0 < β) (h : Reads m s x b S t) (hp : Pulse (2/β-2) S t) :
    m.Super s x ∧ (Law.stretched β).Holds m s x := by
  have hv := div_pos zero_lt_two hβ
  obtain ⟨hs, ht⟩ := scale_super h hp (slow_pow hv) (hits_pow hv)
  exact ⟨hs, stretched h hp hβ ht⟩

theorem expl_stretched (hβ : 0 < β) (h : Reads m s x b S t) (hp : Pulse (-(2/β)-2) S t) :
    m.Explosive s x ∧ (Law.stretched β).Holds m s x := by
  have hv := div_pos zero_lt_two hβ
  obtain ⟨hs, ht⟩ := scale_expl h hp (slow_pow hv) (hits_pow_inv hv)
  exact ⟨hs, stretched h hp hβ ht⟩

theorem doubleExp (h : Reads m s x b S t) (hp : Pulse (-2) S t) :
    m.Super s x ∧ Law.doubleExp.Holds m s x := by
  obtain ⟨hs, c, hc, ht⟩ := scale_super h hp slow_log hits_log
  have hpos := (tendsto_log_atTop.comp h.tendsto_diam).eventually (eventually_gt_atTop 0)
  have hd := (diameter_ratio h hp).log (div_pos (pitch_pos h.pos) (by norm_num)).ne'
  -- log(log D) − 2 log(index) tends to a constant.
  have hr := (ht.inv₀ hc.ne').const_mul 2 |>.add (hd.div_atTop (m.endScale_tendsto s x))
  rw [add_zero] at hr
  have hr' : Tendsto (fun u => log (log (m.endDiam s x u)) / m.endScale s x u)
      ((m.vf d).endFilter s x) (𝓝 (2*c⁻¹)) := by
    refine hr.congr' ?_
    filter_upwards [hpos, (index_top h).eventually slow_count.pos] with u hu hp
    change 2 * (_ / _)⁻¹ + log (_ / _) / _ = _
    change 0 < log (m.endDiam s x u) at hu
    rw [inv_div, ← mul_div_assoc, ← add_div, log_div hu.ne' hp.ne', count, log_pow]
    norm_num
  have hk := mul_pos zero_lt_two (inv_pos.mpr hc)
  obtain ⟨h₁, h₂⟩ := powers (m := m) (s := s) (x := x)
    (R := fun u => log (log (m.endDiam s x u))) zero_lt_one hk
    (by simpa only [Real.rpow_one] using hr')
    (hpos.mono fun _ hu => log_le_self hu.le)
  exact ⟨hs, h₁, h₂, _, hk, hr'⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Square

/-!
## Two-level patterns producing pulses

For stretched/doubly exponential growth we need precision in the average duration,
but are restricted to a finite palette. During a square-index group, hold the
height constant for a prescribed number of blocks and at a second level for the
remainder. Levels are integer multiples of a small rational h (allow also an
initial offset), so the needed palette slopes run through only a fixed finite
set; in particular most slopes are zero.

For a clock of b bits per block, put κ = pitch b · h. At the high level nominal
durations are reduced from those at the low level by a factor d = exp(-2κ).
If target duration in group r, relative to duration at the low level, is
z ∈ [d,1], take proportion (z-d)/(1-d) at the low level (rounding the number
of blocks to within one).

On each constant-level interval the sum of clock-reading errors, scaled by
duration weight, is bounded because of precise readings and at most one
nonzero slope (at the end of the interval). Thus we can meet the asymptotic
target, up to an overall factor since readings include a positive constant
multiplier.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Square

open Filter NC Real Set
open scoped Topology

def factor (κ : ℝ) : ℝ := exp (-κ * 2)

theorem factor_pos (κ : ℝ) : 0 < factor κ :=
  exp_pos _

theorem factor_lt {κ : ℝ} (hκ : 0 < κ) : factor κ < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) zero_lt_two)

structure Pattern (a κ : ℝ) where
  low : ℕ → ℤ
  count : ℕ → ℕ
  z : ℕ → ℝ
  pos : 0 < κ
  diff (r) : |low (r+1) - low r| ≤ 3
  count_le (r) : count r ≤ len r
  lower (r) : factor κ ≤ z r
  error (r) :
    |count r + (len r - (count r : ℝ)) * factor κ - len r * z r| ≤ 1
  correct : ∀ᶠ r in atTop, exp (-κ * low r) * z r = (r : ℝ)^a
  runs_low : Runs .nc ticker low
  runs_count : Runs .nc ticker count

/-- Alphabet for pattern increments. -/
abbrev Letter := Icc (-5 : ℤ) 5

namespace Pattern

variable {a κ : ℝ} (P : Pattern a κ)

def level (j : ℕ) : ℤ :=
  P.low j.sqrt + if j < j.sqrt^2 + P.count j.sqrt then 0 else 2

private theorem diff_level {i j : ℕ} (h : j.sqrt = i.sqrt ∨ j.sqrt = i.sqrt+1) :
    |P.level j - P.level i| ≤ 5 := by
  have hd := abs_le.mp (P.diff i.sqrt)
  unfold level
  rcases h with h|h <;> rw [h] <;> apply abs_le.mpr <;> split_ifs <;> omega

private def flat : Letter := ⟨0, by constructor <;> decide⟩

private def letter (j : ℕ) : Letter :=
  ⟨P.level (j+1) - P.level j, abs_le.mp (P.diff_level (by
    have h₁ : j.sqrt ≤ (j+1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ j)
    have h₂ := Nat.sqrt_le_sqrt (show j+1 ≤ _ from Nat.lt_succ_sqrt j)
    rw [Nat.sqrt_eq] at h₂
    omega))⟩

private theorem letter_eq_flat {j : ℕ} (h : P.level (j+1) = P.level j) : P.letter j = flat :=
  Subtype.ext (sub_eq_zero.mpr h)

private theorem in_group {r j : ℕ} (hj : j ∈ Ico (r^2) ((r+1)^2)) : j.sqrt = r :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hj.2)) (Nat.le_sqrt'.mpr hj.1)

private theorem low_level {r j : ℕ} (hj : j ∈ Ico (r^2) (r^2 + P.count r)) :
    P.level j = P.low r := by
  have hc := (Nat.add_le_add_left (P.count_le r) (r^2)).trans_eq (sq_succ r).symm
  rw [level, in_group ⟨hj.1, hj.2.trans_le hc⟩, ite_eq_left hj.2, add_zero]

private theorem high_level {r j : ℕ} (hj : j ∈ Ico (r^2 + P.count r) ((r+1)^2)) :
    P.level j = P.low r + 2 := by
  rw [level, in_group ⟨(Nat.le_add_right ..).trans hj.1, hj.2⟩, ite_eq_right (not_lt.mpr hj.1)]

/-! ### Duration matching -/

private def tick (i : ℤ) : ℝ :=
  exp (-κ * (i - (P.level 0 : ℝ)))

private theorem tick_add (i) : P.tick (i+2) = P.tick i * factor κ := by
  rw [tick, tick, factor, ← exp_add]
  push_cast
  congr 1
  ring

private def Regular (t : ℕ → ℝ) : Prop :=
  ∃ u : Letter → ℝ, (∀ i, 0 < u i) ∧
    Summable (fun j => step t j / P.tick (P.level j) - u (P.letter j))

variable {t : ℕ → ℝ}

private theorem segment (hr : P.Regular t) :
    ∃ v K : ℝ, 0 < v ∧ 0 ≤ K ∧ ∀ (m n : ℕ), m ≤ n → ∀ i,
      (∀ j ∈ Ico m n, P.level j = i) →
        |(t n - t m) / P.tick i - (n - (m : ℝ)) * v| ≤ K := by
  obtain ⟨u, hu, hs⟩ := hr
  let f j := step t j / P.tick (P.level j) - u (P.letter j)
  have hs : Summable f := hs
  obtain ⟨B, hB⟩ := (finite_range (fun i => |u i - u flat|)).bddAbove
  have hb i : |u i - u flat| ≤ B := hB ⟨i, rfl⟩
  let K := (∑' j, |f j|) + B
  have hK : 0 ≤ K := add_nonneg (tsum_nonneg fun _ => abs_nonneg _)
    ((abs_nonneg _).trans (hb flat))
  refine ⟨_, K, hu flat, hK, fun m n hmn i hi => ?_⟩
  rcases hmn.eq_or_lt with rfl|hlt
  · simpa only [sub_self, zero_div, zero_mul, abs_zero]
  let g j := u (P.letter j) - u flat
  have he : (t n - t m) / P.tick i - (n - (m : ℝ)) * u flat =
      ∑ j ∈ Finset.Ico m n, (f j + g j) := by
    rw [← Finset.sum_Ico_sub t hmn, Finset.sum_div, ← Nat.cast_sub hmn, ← Nat.card_Ico,
      ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f g step
    rw [hi j (Finset.mem_Ico.mp hj), sub_add_sub_cancel]
  have hlast : ∑ j ∈ Finset.Ico m n, g j = g (n-1) := by
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_Ico.mpr (by omega)) fun j hj hne => ?_
    obtain hj := Finset.mem_Ico.mp hj
    have e := P.letter_eq_flat ((hi (j+1) ⟨by omega, by omega⟩).trans (hi j hj).symm)
    exact sub_eq_zero.mpr (congrArg u e)
  rw [he, Finset.sum_add_distrib, hlast]
  exact (abs_add_le ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans
    (hs.norm.sum_le_tsum _ (fun _ _ => abs_nonneg _))) (hb _))

private theorem group_error (hr : P.Regular t) :
    ∃ v C : ℝ, 0 < v ∧ ∀ r,
      |step (group t) r / P.tick (P.low r) - len r * P.z r * v| ≤ C := by
  obtain ⟨v, K, hv, _, hseg⟩ := P.segment hr
  refine ⟨v, K + K * factor κ + v, hv, fun r => ?_⟩
  have hlo := hseg (r^2) (r^2 + P.count r) (Nat.le_add_right ..) _ (fun _ => P.low_level)
  rw [Nat.cast_add, add_sub_cancel_left] at hlo
  have hc := (Nat.add_le_add_left (P.count_le r) (r^2)).trans_eq (sq_succ r).symm
  have hhi := hseg _ _ hc _ (fun _ => P.high_level)
  have he : (((r+1)^2 : ℕ) : ℝ) - ((r^2 + P.count r : ℕ) : ℝ) = len r - (P.count r : ℝ) := by
    rw [sq_succ, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
  rw [tick_add, he, ← div_div] at hhi
  have abs_mul_of_nonneg_right (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
      |x*y| = |x| * y := by rw [abs_mul, abs_of_nonneg hy]
  have hd := factor_pos κ
  have hh := mul_le_mul_of_nonneg_right hhi hd.le
  rw [← abs_mul_of_nonneg_right _ hd.le, sub_mul, div_mul_cancel₀ _ hd.ne'] at hh
  have he' := mul_le_mul_of_nonneg_right (P.error r) hv.le
  rw [one_mul, ← abs_mul_of_nonneg_right _ hv.le] at he'
  refine le_trans ?_ ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hlo hh)) he'))
  apply le_of_eq
  congr 1
  unfold step group
  ring

private theorem hits (hr : P.Regular t) : Hits a (group t) := by
  obtain ⟨v, C, hv, he⟩ := P.group_error hr
  have ht : Tendsto (fun r => (len r : ℝ) * P.z r) atTop atTop :=
    tendsto_atTop_mono (fun r => mul_le_mul_of_nonneg_left (P.lower r) (Nat.cast_nonneg _))
      ((tendsto_natCast_atTop_atTop.comp len_top).atTop_mul_const (factor_pos κ))
  let c := exp (-κ * P.level 0)
  have hx := ((bounded_div (Eventually.of_forall he) ht).add_const v).div_const c
  rw [zero_add] at hx
  refine ⟨_, div_pos hv (exp_pos _), hx.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0), P.correct] with r hp hc
  have he : P.tick (P.low r) * (len r * P.z r) * c = target a r := by
    rw [target, ← hc, mul_right_comm _ _ c, tick, ← exp_add, ← mul_add, sub_add_cancel,
      mul_left_comm]
  rw [sub_div, mul_div_cancel_left₀ _ hp.ne', sub_add_cancel, div_div, div_div]
  rw [← mul_assoc _ _ c, he]

/-! ### Tape and pulse -/

variable {n : ℕ} {p : Palette n} {g : Letter → Fin (n+1)} {h b : ℝ}

private theorem pulse (hg : ∀ i, slope p (g i) = h * (i.val : ℝ))
    (hk : pitch b * h = κ)
    (hu : Precise b (height p (g ∘ P.letter)) t (g ∘ P.letter)) :
    Pulse a (height p (g ∘ P.letter)) t := by
  have he j : height p (g ∘ P.letter) j = h * (P.level j - (P.level 0 : ℝ)) := by
    induction j with
    | zero => rw [height_zero, sub_self, mul_zero]
    | succ j ih =>
      rw [height_succ, ih, Function.comp_apply, hg, ← mul_add]
      rw [show (P.letter j).val = _ - _ from rfl, Int.cast_sub, add_comm (_ - (P.level 0 : ℝ)),
        sub_add_sub_cancel]
  have hw j : weight b (height p (g ∘ P.letter)) j = P.tick (P.level j) := by
    rw [weight_eq_exp, he, ← mul_assoc, neg_mul, hk, tick]
  obtain ⟨u, hu, hs⟩ := hu
  simp only [hw] at hs
  constructor
  · exact P.hits ⟨u ∘ g, fun _ => hu _, hs⟩
  · refine ⟨|h| * 5, fun r => ?_⟩
    rw [step, group, group, he, he, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hd := P.diff_level (i := r^2) (j := (r+1)^2) (.inr (by rw [sq, sq, Nat.sqrt_eq, Nat.sqrt_eq]))
    exact_mod_cast hd

private theorem runs_sqrt : Runs .nc ticker Nat.sqrt := by
  refine (ticker_runs.add (Runs.const 1)).of_least (ticker_poly.add (IsPoly.const _))
    (p := fun j r => j < (r+1)^2) ?_ (Eventually.of_forall fun j => ?_)
  · intro _ _ _ e _ hi _
    exact (ticker_runs.lift e).lt ((hi.add (Runs.const 1)).pow (Runs.const 2) (IsPoly.const _))
  · exact ⟨Nat.lt_succ_of_le (Nat.sqrt_le_self _), Nat.sqrt_lt'.mp (Nat.lt_succ_self _),
      fun _ _ h => Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr h)⟩

private theorem runs_level : Runs .nc ticker P.level := by
  have hp : ticker.Poly Nat.sqrt := ticker_poly.mono (Eventually.of_forall Nat.sqrt_le_self)
  have hl := read_ticker P.runs_low runs_sqrt hp
  have hc := read_ticker P.runs_count runs_sqrt hp
  have he := ticker_runs.lt ((runs_sqrt.pow (Runs.const 2) (IsPoly.const _)).add hc)
  exact hl.intAdd (he.ite (Runs.const 0) (Runs.const 2))

private theorem runs_letter : Runs .nc ticker P.letter :=
  Runs.subtypeMk ((read_ticker P.runs_level (ticker_runs.add (Runs.const 1))
    (ticker_poly.add (IsPoly.const 1))).intSub P.runs_level)

end Pattern

variable {n d : ℕ}

private theorem request (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) :
    Request n d (fun r p => ∃ (h : ℚ) (g : Letter → Fin (r+1)), (0 : ℝ) < h ∧
      ∀ i, slope p (g i) = h * (i.val : ℝ)) := by
  have he : ∀ᶠ h : ℝ in 𝓝 0, ∀ i : Letter, h * i.val ∈ slopes n d := by
    rw [eventually_all]
    intro i
    have ht := (tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)) |>.mul_const (i.val : ℝ)
    rw [zero_mul] at ht
    exact ht.eventually ((isOpen_slopes n d).mem_nhds (zero_mem_slopes hn hd))
  obtain ⟨_, _, hl, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨h, hp, hu⟩ := exists_rat_btwn hl.2
  refine ⟨_, finite_range (fun i : Letter => h * i.val), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [Rat.cast_mul, Rat.cast_intCast]
    exact hs ⟨hl.1.trans hp, hu⟩ i
  · intro r p _ hc
    choose g hg using (fun i : Letter => hc _ ⟨i, rfl⟩)
    exact ⟨h, g, hp, by simpa only [Rat.cast_mul, Rat.cast_intCast] using hg⟩

/-- Reduce a schedule design problem to hitting group averages by two-level patterns. -/
theorem build (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) {a : ℝ}
    (hp : ∀ (b : ℕ) (h : ℚ), 0 < b → (0 : ℝ) < h → Nonempty (Pattern a (pitch b * h)))
    {G : Goal n d} (hG : ∀ {b m s x S t}, Reads m s x b S t → Pulse a S t → G m s x) :
    Build n d G := by
  intro m z
  apply (request hn hd).mono
  rintro _ _ _ ⟨h, g, hh, hg⟩ b hb I
  obtain ⟨P⟩ := hp b h hb hh
  exact ⟨fun _ => g ∘ P.letter, ticker_chat I (P.runs_letter.finite g), Budget.const _,
    fun _ _ _ _ _ hr hu => hG hr (P.pulse hg rfl hu)⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Square

/-! ## Computing patterns, and assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter NC Real Set
open scoped Topology

namespace Square

variable {κ a : ℝ}

private theorem near {f : ℕ → ℝ} (h : RunsR .nc ticker f) :
    ∃ i : ℕ → ℤ, Runs .nc ticker i ∧ ∀ r, |(i r : ℝ) - f r| < 1 := by
  obtain ⟨i, hi, he⟩ := h.intNear
  exact ⟨i, hi, fun r => (eventually_top.mp he r).trans_lt (by norm_num)⟩

private theorem bracket {f : ℕ → ℝ} (h : RunsR .nc ticker f) :
    ∃ i : ℕ → ℤ, Runs .nc ticker i ∧ ∀ r, f r - i r ∈ Icc 0 2 := by
  obtain ⟨i, hi, he⟩ := near (h.sub RunsR.one)
  refine ⟨i, hi, fun r => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (he r).le
  constructor
  · linear_combination hu
  · linear_combination hl

private theorem near_nat {f : ℕ → ℝ} (h : RunsR .nc ticker f)
    (hf : ∀ r, f r ∈ Icc 0 (len r : ℝ)) :
    ∃ k : ℕ → ℕ, Runs .nc ticker k ∧ (∀ r, k r ≤ len r) ∧ ∀ r, |(k r : ℝ) - f r| ≤ 1 := by
  obtain ⟨i, hi, he⟩ := near h
  have hl r : 0 ≤ i r := by
    have hlo : (-1 : ℝ) < i r :=
      (abs_lt.mp (he r)).1.trans_le (sub_le_self _ (hf r).1)
    have hi' : (-1 : ℤ) < i r := by exact_mod_cast hlo
    omega
  refine ⟨_, hi.intToNat, fun r => Int.toNat_le.mpr ?_, fun r => ?_⟩
  · have hhi : (i r : ℝ) < len r + 1 := by
      linear_combination (abs_lt.mp (he r)).2 + (hf r).2
    have : i r < (len r : ℤ) + 1 := by exact_mod_cast hhi
    omega
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (hl r)]
    exact (he r).le

private theorem duration_split {d : ℝ} {z : ℕ → ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (nd : RunsR .nc ticker (fun _ => d)) (nz : RunsR .nc ticker z)
    (hz : ∀ r, z r ∈ Icc d 1) :
    ∃ k : ℕ → ℕ, Runs .nc ticker k ∧ (∀ r, k r ≤ len r) ∧
      ∀ r, |k r + (len r - (k r : ℝ)) * d - len r * z r| ≤ 1 := by
  let f r := (len r : ℝ) * (z r - d) / (1 - d)
  have hp := sub_pos.mpr hd'
  have nl : Runs .nc ticker len :=
    ((Runs.const 2).mul ticker_runs).add (Runs.const 1)
  have nf : RunsR .nc ticker f :=
    ((RunsR.natCast nl).mul (nz.sub nd)).div (RunsR.one.sub nd)
      (Guarded.const (norm_pos_iff.mpr hp.ne'))
  have hf r : f r ∈ Icc 0 (len r : ℝ) := by
    have hl := Nat.cast_nonneg (α := ℝ) (len r)
    exact ⟨div_nonneg (mul_nonneg hl (sub_nonneg.mpr (hz r).1)) hp.le,
      (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hz r).2 _) hl)⟩
  obtain ⟨k, nk, hk, he⟩ := near_nat nf hf
  refine ⟨k, nk, hk, fun r => ?_⟩
  have eq : k r + (len r - (k r : ℝ)) * d - len r * z r = (k r - f r) * (1 - d) := by
    unfold f
    rw [sub_mul (k r : ℝ), div_mul_cancel₀ _ hp.ne']
    ring
  rw [eq, abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_left hp.le (he r)).trans (sub_le_self _ hd)

/-- Ideal level `c*log r`, flattened on a finite initial segment. -/
private theorem profile {c : ℝ} (hc : RunsR .nc ticker (fun _ => c)) :
    ∃ f, RunsR .nc ticker f ∧ (∀ r, |f (r+1) - f r| ≤ 1) ∧
      ∀ᶠ r in atTop, f r = c * log (r : ℝ) := by
  have he : Tendsto (fun r : ℕ => c * log ((r+1 : ℕ) : ℝ) - c * log r) atTop (𝓝 0) := by
    have ht := (((tendsto_natCast_div_add_atTop (1 : ℝ)).log one_ne_zero).neg).const_mul c
    rw [log_one, neg_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with r hr
    rw [log_div hr.ne' (by positivity), neg_sub, mul_sub, Nat.cast_add, Nat.cast_one]
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (he.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)))
  refine ⟨fun r => c * log ((max m r : ℕ) : ℝ), ?_, ?_, ?_⟩
  · have hg := (Guarded.const (C := ticker) zero_lt_one)
    refine hc.mul ((RunsR.natCast ((Runs.const m).maxNat ticker_runs)).log (hg.mono ?_))
    exact Eventually.of_forall fun r =>
      (Nat.one_le_cast.mpr (hm _ (le_max_left m r)).1).trans (le_abs_self _)
  · intro r
    dsimp only
    rcases le_or_gt m r with hr|hr
    · rw [max_eq_right hr, max_eq_right (hr.trans (Nat.le_succ r))]
      exact abs_le.mpr (hm _ hr).2
    · rw [max_eq_left hr.le, max_eq_left (show r+1 ≤ m from hr), sub_self, abs_zero]
      exact zero_le_one
  · filter_upwards [eventually_ge_atTop m] with r hr
    rw [max_eq_right hr]

private theorem exists_pattern (hp : 0 < κ)
    (nk : RunsR .nc ticker (fun _ => κ)) (na : RunsR .nc ticker (fun _ => a)) :
    Nonempty (Pattern a κ) := by
  have hm := neg_nonpos.mpr hp.le
  have hne := neg_ne_zero.mpr hp.ne'
  obtain ⟨f, nf, hf, hf'⟩ := profile (na.div nk.neg (Guarded.const (norm_pos_iff.mpr hne)))
  obtain ⟨i, ni, hi⟩ := bracket nf
  let z r := exp (-κ * (f r - i r))
  have hz r : z r ∈ Icc (factor κ) 1 :=
    ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hi r).2 hm),
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm (hi r).1)⟩
  have nz : RunsR .nc ticker z :=
    (nk.neg.mul (nf.sub (RunsR.intCast ni))).exp
      ((Moderate.const 1).mono (Eventually.of_forall fun r => (hz r).2))
  have nd : RunsR .nc ticker (fun _ => factor κ) :=
    (nk.neg.mul (by nc)).exp (Moderate.const _)
  obtain ⟨k, nc', hlen, he⟩ := duration_split (factor_pos _).le (factor_lt hp) nd nz hz
  refine ⟨⟨i, k, z, hp, ?_, hlen, fun r => (hz r).1, he, ?_, ni, nc'⟩⟩
  · intro r
    have : |(i (r+1) : ℝ) - i r| ≤ 3 := by
      apply abs_le.mpr
      constructor
      · linear_combination (abs_le.mp (hf r)).1 + (hi r).1 + (hi (r+1)).2
      · linear_combination (abs_le.mp (hf r)).2 + (hi r).2 + (hi (r+1)).1
    exact_mod_cast this
  · filter_upwards [hf', tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with r hf hr
    unfold z
    rw [← exp_add, ← mul_add, add_sub_cancel, hf, ← mul_assoc,
      mul_div_cancel₀ _ hne, Real.rpow_def_of_pos hr, mul_comm a]

private theorem patterns (na : RunsR .nc ticker (fun _ => a))
    (b : ℕ) (h : ℚ) (hb : 0 < b) (hh : (0 : ℝ) < h) :
    Nonempty (Pattern a (pitch b * h)) := by
  refine exists_pattern (mul_pos (pitch_pos (Nat.cast_pos.mpr hb)) hh) ?_ na
  have nl : RunsR .nc ticker (fun _ => log 2) := RunsR.log (by nc) (Guarded.const (by norm_num))
  exact ((RunsR.natCast (Runs.const b)).mul nl).mul (by nc)

end Square

open Square

private theorem nc_stretch {β : ℝ} (hp : 0 < β) (ha : IsAlgebraic ℚ β) :
    RunsR .nc ticker (fun _ => 2 / β) :=
  RunsR.div (by nc) (NCConst.of_isAlgebraic ha ticker) (Guarded.const (norm_pos_iff.mpr hp.ne'))

private theorem laws (n d : ℕ) (_hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) : AllLaws n d := by
  constructor
  · intro l hl
    cases l with
    | finite _ _ =>
      rcases hl.2.2.2 with h | ⟨rfl, h⟩
      · exact build_finite_super hd hl.1 hl.2.1 hl.2.2.1
          (NCConst.of_isAlgebraic h.1) (NCConst.of_isAlgebraic h.2)
      · exact build_light_super hd hl.1 h
    | unbounded _ =>
      exact build_unbounded_super hd hl.1 hl.2.1 (NCConst.of_isAlgebraic hl.2.2)
    | exp => exact build_exp hl.1 hd
    | stretched β =>
      exact build hl.1 hd (patterns ((nc_stretch hl.2.1 hl.2.2).sub (by nc)))
        (fun hr hp => super_stretched hl.2.1 hr hp)
    | doubleExp =>
      exact build hl.1 hd (patterns (by nc)) (fun hr hp => doubleExp hr hp)
  · intro l hl
    cases l with
    | finite _ _ =>
      rcases hl.2.2.2 with h | ⟨rfl, h⟩
      · exact build_finite_expl hd hl.1 hl.2.1 hl.2.2.1
          (NCConst.of_isAlgebraic h.1) (NCConst.of_isAlgebraic h.2)
      · exact build_light_expl hd hl.1 h
    | unbounded _ =>
      exact build_unbounded_expl hd hl.1 hl.2.1 (NCConst.of_isAlgebraic hl.2.2)
    | stretched β =>
      exact build hl.1 hd (patterns ((nc_stretch hl.2.1 hl.2.2).neg.sub (by nc)))
        (fun hr hp => expl_stretched hl.2.1 hr hp)
    | exp | doubleExp => exact hl.2.elim

/-- Paper I Theorem B (anomalous adjustments, centered joint), from the
positive-volume construction. -/
public theorem anomalousStrong (pb : PaletteBlocks) : AnomalousStrong :=
  realization_of_laws pb laws

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates
