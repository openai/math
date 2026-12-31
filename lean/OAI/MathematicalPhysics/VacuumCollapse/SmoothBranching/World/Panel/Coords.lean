module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinates for the panel and rounded fold

We use sharp chamber rectangles as in `World.Coords`. The upper evolution
starts at a *rounded* fold cut. This file sets up its coordinates and
marking (Za5.1). No metric here.

In the panel use I coordinates. Writing `τ = tau`, `t = time`, `r = τ+t`,
the sharp upper cut is `min τ t = 0`. For `bend` a rounded positive part
at scale `1 / 20`, set

`roof = τ − bend (τ − t)`.

Then the rounded cut is `roof = 0`. The rounding stays in `τ,t ≥ 0`
and is confined to `r ≤ 1 / 10`. Its conormal is a convex combination
of the two clocks' conormals. We mark this cut by coordinates
`z = exp(−τ/50) • x`. On the straight parts the marking is particularly
simple: identity on the leg and radial inversion on E's top.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel

set_option autoImplicit false

noncomputable section
open Real Set Filter
open scoped Topology ContDiff

/-! ## Rounded positive part -/

private def step (x : ℝ) : ℝ := smoothTransition (20 * x)
private def prim (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, step y
private def lag : ℝ := 1 / 20 - prim (1 / 20)

private theorem step_cd : ContDiff ℝ ∞ step :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem prim_hd (x : ℝ) : HasDerivAt prim (step x) x := by
  have h := step_cd.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem prim_cd : ContDiff ℝ ∞ prim := by
  rw [contDiff_infty_iff_deriv, show deriv prim = step from funext fun x => (prim_hd x).deriv]
  exact ⟨fun x => (prim_hd x).differentiableAt, step_cd⟩

private theorem prim_mono : Monotone prim :=
  monotone_of_hasDerivAt_nonneg prim_hd (fun _ => smoothTransition.nonneg _)

private theorem diff_mono : Monotone fun x => x - prim x :=
  monotone_of_hasDerivAt_nonneg (f' := fun x => 1 - step x)
    (fun x => (hasDerivAt_id' x).sub (prim_hd x))
    (fun _ => sub_nonneg.mpr (smoothTransition.le_one _))

private theorem prim_lo {x : ℝ} (h : x ≤ 0) : prim x = 0 := by
  have e : EqOn step (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge h]
    exact fun y hy => smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy.2)
  rw [prim, intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_zero]

private theorem prim_hi {x : ℝ} (h : 1 / 20 ≤ x) : prim x = x - lag := by
  have e : EqOn step (fun _ => 1) (uIcc (1 / 20) x) := by
    rw [uIcc_of_le h]
    exact fun y hy => smoothTransition.one_of_one_le (by linarith only [hy.1])
  unfold lag prim
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (step_cd.continuous.intervalIntegrable 0 (1 / 20))
      (step_cd.continuous.intervalIntegrable (1 / 20) x),
    intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private theorem lag_nonneg : 0 ≤ lag := by
  have h := diff_mono (show 0 ≤ (1 / 20 : ℝ) by norm_num)
  dsimp only at h
  rwa [prim_lo le_rfl, sub_zero] at h

private theorem lag_le : lag ≤ 1 / 20 := by
  apply sub_le_self
  exact (prim_lo le_rfl).ge.trans (prim_mono (by norm_num))

/-- Positive part, rounded from above at scale 1 / 20 with slopes in [0, 1]. -/
public def bend (x : ℝ) : ℝ := prim (x + lag)

public theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  prim_cd.comp (contDiff_id.add contDiff_const)

public theorem deriv_bend (x : ℝ) : deriv bend x ∈ Icc 0 1 := by
  unfold bend
  rw [deriv_comp_add_const, (prim_hd _).deriv]
  exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

public theorem bend_lo {x : ℝ} (h : x ≤ -(1 / 20)) : bend x = 0 :=
  prim_lo (by linarith only [h, lag_le])

public theorem bend_hi {x : ℝ} (h : 1 / 20 ≤ x) : bend x = x := by
  rw [bend, prim_hi (h.trans (le_add_of_nonneg_right lag_nonneg)), add_sub_cancel_right]

private theorem bend_mono : Monotone bend :=
  fun _ _ h => prim_mono (by gcongr)

private theorem sub_bend_mono {x y : ℝ} (h : x ≤ y) :
    x - bend x ≤ y - bend y := by
  unfold bend
  linarith only [diff_mono (show x + lag ≤ y + lag by gcongr)]

public theorem bend_nonneg (x : ℝ) : 0 ≤ bend x :=
  calc
    0 = bend (min x (-(1 / 20))) := (bend_lo (min_le_right ..)).symm
    _ ≤ _ := bend_mono (min_le_left ..)

public theorem le_bend (x : ℝ) : x ≤ bend x := by
  have h := sub_bend_mono (le_max_left x (1 / 20))
  rwa [bend_hi (le_max_right ..), sub_self, sub_nonpos] at h

public theorem bend_small {x : ℝ} (hl : -(1 / 20) ≤ x) (hu : x ≤ 1 / 20) :
    bend x ≤ 1 / 20 ∧ bend x - x ≤ 1 / 20 := by
  refine ⟨(bend_mono hu).trans (bend_hi le_rfl).le, ?_⟩
  have h := sub_bend_mono hl
  rwa [bend_lo le_rfl, sub_zero, neg_le, neg_sub] at h

/-! ## Panel clocks -/

@[expose] public section

def tau (q : V 4) : ℝ := q 0
def time (q : V 4) : ℝ := switch q 0
def radius (q : V 4) : ℝ := radClock (sp q)
def roof (q : V 4) : ℝ := tau q - bend (tau q - time q)

theorem contDiff_tau : ContDiff ℝ ∞ tau := contDiff_apply ℝ ℝ 0

theorem contDiff_time : ContDiff ℝ ∞ time := contDiff_tau.comp contDiff_switch

theorem time_eq (q : V 4) : time q = radius q - tau q := rfl

theorem radius_eq (q : V 4) : radius q = tau q + time q := by
  rw [time_eq, add_sub_cancel]

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  rw [funext radius_eq]
  exact contDiff_tau.add contDiff_time

theorem contDiff_roof : ContDiff ℝ ∞ roof :=
  contDiff_tau.sub (contDiff_bend.comp (contDiff_tau.sub contDiff_time))

@[simp] theorem tau_tx (s : ℝ) (x : V 3) : tau (tx s x) = s := tx_zero ..

@[simp] theorem radius_tx (s : ℝ) (x : V 3) : radius (tx s x) = radClock x := by
  rw [radius, sp_tx]

@[simp] theorem time_tx (s : ℝ) (x : V 3) : time (tx s x) = radClock x - s := by
  rw [time_eq, tau_tx, radius_tx]

theorem roof_le_tau (q : V 4) : roof q ≤ tau q :=
  sub_le_self _ (bend_nonneg _)

theorem roof_le_time (q : V 4) : roof q ≤ time q := by
  rw [roof, sub_le_comm]
  exact le_bend _

theorem roof_eq_tau {q : V 4} (h : tau q - time q ≤ -(1 / 20)) :
    roof q = tau q := by
  rw [roof, bend_lo h, sub_zero]

theorem roof_eq_time {q : V 4} (h : 1 / 20 ≤ tau q - time q) :
    roof q = time q := by
  rw [roof, bend_hi h, sub_sub_cancel]

theorem flat_of_roof {q : V 4} (hr : 1 / 10 < radius q) (h : roof q ≤ 0) :
    tau q - time q < -(1 / 20) ∨ 1 / 20 < tau q - time q := by
  refine or_iff_not_imp_left.mpr fun hlo => lt_of_not_ge fun hhi => ?_
  have hb := bend_small (le_of_not_gt hlo) hhi
  rw [roof] at h
  rw [radius_eq] at hr
  linarith only [hb.1, hb.2, h, hr]

/-! ## Radial shifts and inversion -/

/-- Half-step notation: add twice `s` to the radial clock. -/
def shift (s : ℝ) (x : V 3) : V 3 := exp (s / 50) • x

theorem contDiff_shift :
    ContDiff ℝ ∞ (fun p : ℝ × V 3 => shift p.1 p.2) :=
  (contDiff_fst.div_const _).exp.smul contDiff_snd

@[simp] theorem shift_zero (x : V 3) : shift 0 x = x := by
  rw [shift, zero_div, exp_zero, one_smul]

theorem shift_shift (s t : ℝ) (x : V 3) :
    shift s (shift t x) = shift (s + t) x := by
  unfold shift
  rw [smul_smul, add_div, exp_add]

theorem radClock_shift {x : V 3} {s : ℝ}
    (hx : -75 ≤ radClock x) (hs : -75 ≤ radClock x + 2 * s) :
    radClock (shift s x) = radClock x + 2 * s := by
  rw [radClock_eq_iff hs, shift, rad_smul, abs_of_pos (exp_pos _),
    ← radiusAt_radClock (large_of_radClock hx)]
  unfold radiusAt
  rw [add_div, exp_add, show 2 * s / 100 = s / 50 by ring]
  exact (mul_comm ..).trans (mul_assoc ..)

/-- Radial inversion fixing the rim (on the logarithmic range). -/
def invert (x : V 3) : V 3 := shift (-radClock x) x

theorem contDiff_invert : ContDiff ℝ ∞ invert :=
  contDiff_shift.comp (contDiff_radClock.neg.prodMk contDiff_id)

theorem radClock_invert {x : V 3} (hx : radClock x ∈ Icc (-75) 75) :
    radClock (invert x) = -radClock x := by
  rw [invert, radClock_shift hx.1 (by linarith only [hx.2])]
  ring

theorem dir_invert (x : V 3) : dir (invert x) = dir x :=
  dir_smul (exp_pos _) x

theorem invert_invert {x : V 3} (hx : radClock x ∈ Icc (-75) 75) :
    invert (invert x) = x := by
  rw [invert, radClock_invert hx, invert, shift_shift, neg_add_cancel, shift_zero]

theorem eventually_invert {x : V 3} (hx : radClock x ∈ Ioo (-75) 75) :
    invert ∘ invert =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_radClock.continuousAt (isOpen_Ioo.mem_nhds hx)] with y hy
  exact invert_invert (Ioo_subset_Icc_self hy)

theorem radClock_lt_of_small {x : V 3} (hx : rad x ≤ 1 / 5) :
    radClock x < 75 := by
  rw [← not_le, le_radClock_iff (by norm_num)]
  unfold radiusAt rim
  linarith only [hx, add_one_le_exp (75 / 100)]

theorem radClock_annulus {x : V 3} (hx : x ∈ annulus) :
    radClock x ∈ Ioo (-75) 75 :=
  ⟨(show (-75 : ℝ) < 0 by norm_num).trans_le (radClock_nonneg.mpr hx.1),
    radClock_lt_of_small (hx.2.trans (by norm_num [stop]))⟩

/-! ## Fold marking -/

def mark (z : V 3) : V 4 :=
  let h := bend (-radClock z)
  tx h (shift h z)

/-- Fold label projection. -/
def label (q : V 4) : V 3 := shift (-tau q) (sp q)

theorem contDiff_mark : ContDiff ℝ ∞ mark :=
  let h := contDiff_bend.comp contDiff_radClock.neg
  (txCLE 3).contDiff.comp (h.prodMk (contDiff_shift.comp (h.prodMk contDiff_id)))

theorem contDiff_label : ContDiff ℝ ∞ label :=
  contDiff_shift.comp (contDiff_tau.neg.prodMk ((txCLE 3).symm.contDiff.snd))

theorem tau_mark (z : V 3) : tau (mark z) = bend (-radClock z) := rfl

@[simp] theorem label_mark (z : V 3) : label (mark z) = z := by
  rw [label, tau_mark]
  unfold mark
  dsimp only
  rw [sp_tx, shift_shift, neg_add_cancel, shift_zero]

theorem injective_mark : Function.Injective mark :=
  Function.LeftInverse.injective label_mark

theorem radius_mark {z : V 3} (hz : -75 ≤ radClock z) :
    radius (mark z) = radClock z + 2 * tau (mark z) := by
  rw [tau_mark]
  unfold mark
  dsimp only
  rw [radius_tx, radClock_shift hz]
  exact hz.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (bend_nonneg _)))

theorem diff_mark {z : V 3} (hz : -75 ≤ radClock z) :
    time (mark z) - tau (mark z) = radClock z := by
  rw [time_eq, radius_mark hz]
  ring

theorem roof_mark {z : V 3} (hz : -75 ≤ radClock z) :
    roof (mark z) = 0 := by
  rw [roof, ← neg_sub (time _) (tau _), diff_mark hz, tau_mark, sub_self]

theorem eventually_roof_mark {z : V 3} (hz : -75 < radClock z) :
    ∀ᶠ y in 𝓝 z, roof (mark y) = 0 := by
  filter_upwards [continuous_radClock.continuousAt (lt_mem_nhds hz)] with y hy
  exact roof_mark hy.le

/-- On the common leg the marking is just `z`. -/
theorem mark_leg {z : V 3} (h : 1 / 20 ≤ radClock z) :
    mark z = tx 0 z := by
  unfold mark
  dsimp only
  rw [bend_lo (neg_le_neg h), shift_zero]

/-- On E top the marking is radial inversion. -/
theorem mark_top {z : V 3} (hl : -75 ≤ radClock z) (hu : radClock z ≤ -(1 / 20)) :
    mark z = switch (tx 0 (invert z)) := by
  rw [switch_tx, sub_zero, radClock_invert ⟨hl, hu.trans (by norm_num)⟩]
  unfold mark
  dsimp only
  rw [bend_hi (le_neg.mpr hu)]
  rfl

theorem eventually_mark_leg {z : V 3} (h : 1 / 20 < radClock z) :
    ∀ᶠ y in 𝓝 z, mark y = tx 0 y := by
  filter_upwards [continuous_radClock.continuousAt (lt_mem_nhds h)] with y hy
  exact mark_leg hy.le

theorem eventually_mark_top {z : V 3} (hl : -75 < radClock z) (hu : radClock z < -(1 / 20)) :
    ∀ᶠ y in 𝓝 z, mark y = switch (tx 0 (invert y)) := by
  filter_upwards [continuous_radClock.continuousAt (Ioo_mem_nhds hl hu)] with y hy
  exact mark_top hy.1.le hy.2.le

theorem radius_mark_le {z : V 3} {a : ℝ}
    (hz : -75 ≤ radClock z) (ha : 1 / 10 ≤ a)
    (hl : -a ≤ radClock z) (hu : radClock z ≤ a) :
    radius (mark z) ≤ a := by
  by_contra! hr
  have hh := roof_mark hz
  rcases flat_of_roof (ha.trans_lt hr) hh.le with h | h
  · rw [roof_eq_tau h.le] at hh
    rw [radius_mark hz, hh, mul_zero, add_zero] at hr
    exact hu.not_gt hr
  · rw [roof_eq_time h.le] at hh
    rw [radius_eq, hh] at hr
    linarith only [diff_mark hz, hh, hr, hl]

theorem radClock_label {q : V 4} (h : roof q = 0) (hr : radius q ≤ 75) :
    radClock (label q) = time q - tau q := by
  have h₁ := h.ge.trans (roof_le_tau q)
  have h₂ := h.ge.trans (roof_le_time q)
  have e : radClock (sp q) = tau q + time q := radius_eq q
  rw [radius_eq] at hr
  rw [label, radClock_shift, e]
  · ring
  · linarith only [e, h₁, h₂]
  · linarith only [e, h₂, hr]

theorem mark_label {q : V 4} (h : roof q = 0) (hr : radius q ≤ 75) :
    mark (label q) = q := by
  have ht := sub_eq_zero.mp h
  unfold mark
  rw [radClock_label h hr, neg_sub, ← ht]
  dsimp only
  rw [label, shift_shift, add_neg_cancel, shift_zero, tau, tx_sp]

/-! ## Label sets

A top set `S` in the annulus containing the rim determines an exterior
label set; if `S` is for example described by a radial upper bound, then
its exterior label set has the corresponding radial lower bound.
-/

def exterior (S : Set (V 3)) : Set (V 3) :=
  {z | 0 ≤ radClock z} ∪ invert '' S

def labels (ann : Set (V 4)) : Set (V 3) :=
  exterior {x | tx 0 x ∈ ann}

theorem exterior_mono : Monotone exterior :=
  fun _ _ h => union_subset_union Subset.rfl (image_mono h)

theorem labels_mono : Monotone labels :=
  fun _ _ h => exterior_mono (preimage_mono h)

variable {S : Set (V 3)} {z : V 3}

theorem mem_exterior_of_leg (hz : 0 ≤ radClock z) : z ∈ exterior S :=
  Or.inl hz

theorem invert_mem_exterior (hz : z ∈ S) : invert z ∈ exterior S :=
  Or.inr (mem_image_of_mem _ hz)

theorem mem_exterior_of_invert (hc : radClock z ∈ Icc (-75) 75)
    (hz : invert z ∈ S) : z ∈ exterior S := by
  simpa only [invert_invert hc] using invert_mem_exterior hz

theorem closed_exterior (h : IsCompact S) : IsClosed (exterior S) :=
  (isClosed_le continuous_const continuous_radClock).union
    (h.image contDiff_invert.continuous).isClosed

theorem radClock_of_mem_exterior
    (h : ∀ x ∈ S, radClock x ∈ Ioo (-75) 75)
    (hz : z ∈ exterior S) : -75 < radClock z := by
  rcases hz with hl | ⟨x, hx, rfl⟩
  · exact lt_of_lt_of_le (by norm_num : (-75 : ℝ) < 0) hl
  · rw [radClock_invert (Ioo_subset_Icc_self (h x hx))]
    exact neg_lt_neg (h x hx).2

theorem invert_of_mem_exterior
    (h : ∀ x ∈ S, radClock x ∈ Ioo (-75) 75)
    (hz : z ∈ exterior S) (hn : radClock z < 0) : invert z ∈ S := by
  rcases hz with hl | ⟨x, hx, rfl⟩
  · exact (hn.not_ge hl).elim
  · rwa [invert_invert (Ioo_subset_Icc_self (h x hx))]

variable {ann : Set (V 4)}

private theorem bound_section (h : ann ⊆ eCoords) (x : V 3)
    (hx : tx 0 x ∈ ann) : radClock x ∈ Ioo (-75) 75 :=
  radClock_annulus (tx_mem_eCoords.mp (h hx)).2

theorem radClock_of_mem_labels (h : ann ⊆ eCoords)
    (hz : z ∈ labels ann) : -75 < radClock z :=
  radClock_of_mem_exterior (bound_section h) hz

theorem invert_of_mem_labels (h : ann ⊆ eCoords)
    (hz : z ∈ labels ann) (hn : radClock z < 0) :
    tx 0 (invert z) ∈ ann :=
  invert_of_mem_exterior (bound_section h) hz hn

theorem mem_labels_of_leg (hz : 0 ≤ radClock z) : z ∈ labels ann :=
  mem_exterior_of_leg hz

theorem invert_mem_labels (hz : tx 0 z ∈ ann) : invert z ∈ labels ann :=
  invert_mem_exterior hz

theorem closed_labels (h : ann ⊆ eCoords) (hc : IsClosed ann) :
    IsClosed (labels ann) := by
  apply closed_exterior
  have ht : Continuous (fun z : V 3 => tx 0 z) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  exact isCompact_annulus.of_isClosed_subset (hc.preimage ht)
    (fun _ hz => (tx_mem_eCoords.mp (h hz)).2)

theorem compact_radClock_le {s : ℝ} (hs : -75 ≤ s) :
    IsCompact {z | radClock z ≤ s} := by
  simp_rw [radClock_le_iff hs]
  exact isCompact_rad_le _

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel
