module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsAxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Separation and motion of leak thresholds

ADS Y. We establish the elementary calculus of the sliding scales.
The scales are almost constant on halo intervals; we give a procedure
for taking their values in and out of estimates there, even in the
terminal taper.

We also track the domain of good transport (active halos) and of
significant weights through deep operator calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Stretch

set_option autoImplicit false

noncomputable section

open scoped Ultra.Auction
open Ultra Years Micro RM

variable [Request] [Design] [Scene]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

@[local price_rule faint 0] theorem faint_gap : 1 ≺[faint] m⁻¹ := huge.one_strict
@[local price_rule coarse 0] theorem coarse_gap : m⁻¹ ≐[coarse] 1 := huge.same_poly

section

open scoped Years.TimePrice

/-! ### Power displacements

The angular exponential barely affects absolute thresholds. -/

variable [Pace] [Span]

public theorem shift [Sparse] [Timing] [GoodSpan] (t : Hy ℝ) :
    Ev (N ^ (-0.001 * zed) ≤ Real.exp (iota * slow t) ∧
        Real.exp (iota * slow t) ≤ N ^ (0.001 * zed)) := by
  have h : Ev (sigma * tT ≤ (1 - gam) * -Real.log m) :=
    (GoodSpan.timeOK.and Timing.rates).mono fun h => by
      rw [mul_comm]
      exact (le_div_iff₀ ((Real.rpow_pos_of_pos M_pos _).trans_le h.2.1)).mp h.1.2
  have z : Ev (-(-Real.log m) ≤ slow t ∧ slow t ≤ -Real.log m) := by
    have hd : Ev (d ≤ 1) := by price []
    price [Timing.slow_bound t, h, hd]
  price [z]

attribute [local price_def] toll seam bootP bootL

section
variable [sp : Sparse]
include sp

theorem axle_lt (s : SeasonSlot) {a a' : Slide} (h : a < a') (t : Hy ℝ) :
    axle s a t ≺[faint] axle s a' t := by
  change a.val < a'.val at h
  rcases s with _ | (_|_) <;> simp only [axle] <;> price [h]

theorem wheel_lt (s : SeasonSlot) {a a' : Slide} (h : a < a') (t : Hy ℝ) :
    wheel s a t ≺[faint] wheel s a' t := by
  cases s with
  | none =>
    change a.val < a'.val at h
    simp only [wheel]
    price [h]
  | some s => exact axle_lt _ h t

theorem seam_lt {a a' : Slide} (h : a < a') (t : Hy ℝ) :
    seam a t ≺[faint] seam a' t := by
  change a.val < a'.val at h
  price [h]

variable (a : Slide) (t : Hy ℝ)

theorem axle_lt_boot : axle none a t ≺[faint] bootL t := by
  simp only [axle]
  price [a.property.2]

theorem wheel_lt_boot : wheel none a t ≺[faint] bootP t := by
  simp only [wheel]
  price [a.property.2]

theorem boot_lt_seam : bootP t ≺[faint] seam a t := by
  price [a.property.1]

theorem seam_lt_P : seam a t ≺[faint] P t := by
  price [a.property.2]

end

section
variable [sp : Sparse] [ti : Timing] [ok : GoodSpan]
include sp ti ok

theorem low_lt_axle (s : Season) (a : Slide) (t : Hy ℝ) :
    s.low ≺[faint] axle (some s) a t := by
  cases s <;> simp only [axle, Season.low] <;> price [a.property.1, shift t]

theorem axle_lt_high (s : Season) (a : Slide) (t : Hy ℝ) :
    axle (some s) a t ≺[faint] s.high := by
  cases s <;> simp only [axle, Season.high] <;> price [a.property.2, shift t]

theorem P_wheel {s : SeasonSlot} (hs : s ≠ some .medium)
    (a : Slide) (t : Hy ℝ) :
    P t ≲[faint] N ^ (0.5 : ℝ) * wheel s a t := by
  rcases s with _ | (_|_) <;> simp only [wheel]
  · price [a.property.1]
  · exact (hs rfl).elim
  · simp only [axle]
    price [Timing.P_upper t, a.property.1, shift t]

theorem boot_wheel (a : Slide) (t : Hy ℝ) :
    bootL t ≲[faint] wheel none a t := by
  simp only [wheel]
  price [Timing.P_lower t, a.property.1, shift t]

theorem axle_wheel (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    axle s a t ≲[faint] wheel s a t :=
  match s with
  | none => (axle_lt_boot a t).bound.trans (boot_wheel a t)
  | .some _ => .refl _

theorem P_bound (t : Hy ℝ) : P t ≲[faint] m ^ (-3 : ℝ) := by
  price [Timing.P_upper t]

theorem seam_bound (a : Slide) (t : Hy ℝ) : seam a t ≲[faint] m ^ (-3 : ℝ) :=
  (seam_lt_P a t).bound.trans (P_bound t)

theorem wheel_bound (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    wheel s a t ≲[faint] m ^ (-3 : ℝ) := by
  cases s with
  | none => exact (wheel_lt_boot a t).bound.trans ((boot_lt_seam a t).bound.trans (seam_bound a t))
  | some s =>
    refine (axle_lt_high s a t).bound.trans ?_
    cases s <;> simp only [Season.high] <;> price []

theorem axle_N {s : SeasonSlot} (hs : s ≠ some .medium) (a : Slide) (t : Hy ℝ) :
    N ≲[faint] axle s a t := by
  rcases s with _ | (_|_)
  · simp only [axle]
    price [shift t, a.property.1]
  · exact (hs rfl).elim
  · refine Budget.Bound.trans ?_ (low_lt_axle _ _ _).bound
    simp only [Season.low]
    price []

theorem axle_low (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    toll⁻¹ ≲[faint] axle s a t := by
  by_cases hs : s = some .medium
  · subst s
    refine Budget.Bound.trans ?_ (low_lt_axle _ _ _).bound
    simp only [Season.low]
    price []
  · refine Budget.Bound.trans ?_ (axle_N hs a t)
    price []

end
end

theorem fc : faint ≤ coarse := Budget.subpow_le_poly ..

section

open scoped Years.TimePrice
variable [sp : Sparse]
include sp

theorem toll_small : 1 ≺[faint] toll⁻¹ := by unfold toll; price []

theorem ceiling_poly : m ^ (-3 : ℝ) ≲[coarse] 1 := by price []

theorem toll_bound : toll ≲[faint] m ^ (-3 : ℝ) := by unfold toll; price []

theorem large {l p : Hy ℝ} (hl : toll⁻¹ ≲[faint] l)
    (h : l ≲[faint] p) (hp : p ≲[faint] m ^ (-3 : ℝ)) : LargeAxes l p := by
  have a : 1 ≺[faint] l := fun q => toll_small (hl.trans q)
  have b : 1 ≺[faint] p := fun q => a (h.trans q)
  have c := (hp.mono fc).trans ceiling_poly
  exact ⟨⟨a.bound, (h.mono fc).trans c, b.bound, c⟩, a, b⟩

variable [Pace] [Span] [ti : Timing] [ok : GoodSpan]
include ti ok

theorem axes (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    LargeAxes (axle s a t) (wheel s a t) :=
  large (axle_low ..) (axle_wheel ..) (wheel_bound ..)

theorem boot_axes (t : Hy ℝ) : LargeAxes (bootL t) (bootP t) := by
  let a : Slide := ⟨0.5, by constructor <;> norm_num⟩
  exact large ((axle_low none a t).trans (axle_lt_boot a t).bound)
    ((boot_wheel a t).trans (wheel_lt_boot a t).bound)
    ((boot_lt_seam a t).bound.trans (seam_bound a t))

theorem W_bound (t : Hy ℝ) : W t ≲[faint] m ^ (-3 : ℝ) := by
  have h : Ev (W t ≤ (mu t)⁻¹) := .of_forall (W_le t)
  price [h, Timing.mu_lower t]

end

section
variable {l : Hy ℝ}

theorem toll_inv (h : toll⁻¹ ≲[faint] l) : l⁻¹ ≲[faint] toll := by
  aprice [h, show Ev (0 < toll) from .of_forall toll_pos]

theorem N_inv (h : N ≲[faint] l) : l⁻¹ ≲[faint] N⁻¹ := by
  aprice [h, show Ev (0 < N) from .of_forall N_pos]

end

/-! ### Moving scales

A flow controls all derivatives relative to the value, in particular
even where tiny. -/

open scoped ContDiff Topology

theorem of_iter {A t : Hy ℝ} {w : Hy (ℝ → ℝ)}
    (cd : Ev (ContDiff ℝ ∞ w)) (h : ∀ k : ℕ, |iteratedDeriv k w t| ≲[faint] A) :
    AllJetAt faint A w t := by
  intro k
  refine JetAt.of_iter (cd.mono fun h => (h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ?_
  intro i hi
  obtain ⟨j, hj⟩ := std_zero_iff.mp ((Std.const k).of_le hi)
  refine .trans (.of_ev_eq (hj.mono fun hij => ?_)) (h j)
  rw [hij, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

theorem deriv_jet {A t : Hy ℝ} {w : Hy (ℝ → ℝ)} (h : AllJetAt faint A w t) :
    AllJetAt faint A (deriv w) t := by
  simpa only [one_mul] using! h.fderiv.clm_apply_const (c := 1) (.const _)

omit [Request] [Design] [Scene] in
theorem per_deriv {f : ℝ → ℝ} {r : ℝ} (h : Function.Periodic f r) :
    Function.Periodic (deriv f) r := fun t => by
  rw [← deriv_comp_add_const, funext h]

structure Flow (w : Hy (ℝ → ℝ)) : Prop where
  pos : Ev (∀ t, 0 < w t)
  per : Ev (Function.Periodic w Yperiod)
  drift (s t : Hy ℝ) (h : Ev (arc s t ≤ d ^ (-4 : ℝ))) : w s ≲ w t
  jet (t : Hy ℝ) : AllJetAt faint (w t) w t
  rev (t : Hy ℝ) : AllJetAt faint (w t)⁻¹ (fun u => (w u)⁻¹) t

namespace Flow

variable {w v : Hy (ℝ → ℝ)}

theorem at_pos (hw : Flow w) (t : Hy ℝ) : Ev (0 < w t) :=
  hw.pos.mono fun h => h _

theorem mul (hw : Flow w) (hv : Flow v) : Flow (fun t => w t * v t) where
  pos := (hw.pos.and hv.pos).mono fun h t => mul_pos (h.1 t) (h.2 t)
  per := (hw.per.and hv.per).mono fun h => h.1.mul h.2
  drift s t h := (hw.drift s t h).mul (hv.drift s t h)
  jet t := (hw.jet t).mul (hv.jet t)
  rev t := by simpa only [mul_inv] using (hw.rev t).mul (hv.rev t)

theorem const {a : Hy ℝ} (ha : Ev (0 < a)) : Flow (fun _ => a) where
  pos := ha.mono fun h _ => h
  per := .of_forall fun _ => rfl
  drift _ _ _ := .rfl
  jet _ := .const (.abs .rfl)
  rev _ := .const (.abs .rfl)

theorem inv (hw : Flow w) : Flow (fun t => (w t)⁻¹) where
  pos := hw.pos.mono fun h t => inv_pos.mpr (h t)
  per := hw.per.mono fun h => h.comp Inv.inv
  drift s t h := by
    have h' := hw.drift t s (h.mono fun h => (arc_comm ..).trans_le h)
    aprice [h', hw.at_pos s, hw.at_pos t]
  jet := hw.rev
  rev t := by simpa only [inv_inv] using hw.jet t

variable [RoughAPI]

theorem coeff (hw : Flow w) {A : Hy ℝ} (h : ∀ t : Hy ℝ, w t ≲[faint] A) :
    OnTime A w :=
  Coeff.of_time hw.per fun t => (hw.jet t).mono (h t)

theorem log (hw : Flow w) :
    OnTime 1 (fun t => w t * deriv (fun u => (w u)⁻¹) t) :=
  Coeff.of_time ((hw.per.and hw.inv.per).mono fun h => h.1.mul (per_deriv h.2))
    fun t => ((hw.jet t).mul (deriv_jet (hw.rev t))).mono
      (.of_ev_eq ((hw.at_pos t).mono fun h => mul_inv_cancel₀ h.ne'))

theorem ratio (hw : Flow w) (hv : Flow v) (h : ∀ t : Hy ℝ, w t ≲[faint] v t) :
    OnTime 1 (fun t => w t / v t) := by
  simp only [div_eq_mul_inv]
  refine (hw.mul hv.inv).coeff fun t => ?_
  exact ((h t).mul .rfl).trans (.of_ev_eq ((hv.at_pos t).mono fun h => mul_inv_cancel₀ h.ne'))

end Flow

theorem exp_jet (x : Hy ℝ) : AllJetAt faint (Real.exp x) Real.exp x := by
  refine of_iter (.of_forall Real.contDiff_exp) fun k => ?_
  have : iteratedDeriv k Real.exp = Real.exp := by
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [this]
  exact .abs .rfl

theorem d_six : d ^ 6 ≲[faint] 1 := by price []
theorem d_small : Ev (d ≤ 1) := by price []

section

variable [Pace] [Span] [ti : Timing] [ok : GoodSpan]
include ti ok

theorem slow_jet (t : Hy ℝ) : AllJetAt faint 1 (fun u => slow u - slow t) t := by
  refine of_iter (Timing.smooth.mono fun h => h.1.sub contDiff_const) ?_
  intro k
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, sub_self, abs_zero]
    exact .const _
  | succ k =>
    refine .trans (.of_le (.of_forall (abs_nonneg _))
      ((Timing.derivatives (k+1) k.succ_ne_zero).mono fun h => ?_)) d_six
    have hs : deriv (fun u => slow u - slow t) = deriv slow := funext fun _ => deriv_sub_const _
    rw [iteratedDeriv_succ', hs, ← iteratedDeriv_succ']
    exact (h t).1

theorem runner_jet (a : ℝ) (t : Hy ℝ) :
    AllJetAt faint (Real.exp (a * slow t)) (fun u => Real.exp (a * slow u)) t := by
  refine AllJetAt.comp_centered (f := fun u => a * slow u) (exp_jet _) ?_
  simp only [← mul_sub]
  simpa only [one_mul] using! (slow_jet t).const_smul (.const a)

theorem runner (a : ℝ) : Flow (fun t => Real.exp (a * slow t)) where
  pos := .of_forall fun _ => Real.exp_pos _
  per := .of_forall (slow_periodic.comp (fun x => Real.exp (a * x)))
  drift s t h := by
    have hd : Ev (|slow s - slow t| ≤ 1) :=
      ((Timing.drift s t h).and d_small).mono fun e => e.1.2.2.2.2.trans e.2
    aprice [hd]
  jet := runner_jet _
  rev t := by simpa only [neg_mul, Real.exp_neg] using runner_jet (-a) t

theorem flow_axle (s : SeasonSlot) (a : Slide) : Flow (axle s a) := by
  match s with
  | none | some .medium =>
    exact (Flow.const (.of_forall (Real.rpow_pos_of_pos N_pos _))).mul (runner _)
  | some .hard =>
    exact (Flow.const (.of_forall
      (mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)))).mul (runner _)

theorem flow_P : Flow P := by
  have h : Ev (0 < N ^ b * m ^ (-gam) * Real.exp (sigma * tT)) :=
    .of_forall (mul_pos (mul_pos (Real.rpow_pos_of_pos N_pos _) (Real.rpow_pos_of_pos m_pos _))
      (Real.exp_pos _))
  change Flow (fun t => P t)
  simpa only [neg_one_mul, mul_assoc, ← Real.exp_add, P, sub_eq_add_neg] using
    (Flow.const h).mul (runner (-1))

theorem flow_wheel (s : SeasonSlot) (a : Slide) : Flow (wheel s a) :=
  match s with
  | none => flow_P.mul (Flow.const (.of_forall (Real.rpow_pos_of_pos N_pos _)))
  | some s => flow_axle (some s) a

theorem flow_seam (a : Slide) : Flow (seam a) :=
  flow_P.mul (Flow.const (.of_forall (Real.rpow_pos_of_pos N_pos _)))

end

theorem relative_jet {w : Hy (ℝ → ℝ)} (cd : Ev (ContDiff ℝ ∞ w)) (t : Hy ℝ)
    (h : ∀ k : ℕ, k ≠ 0 → Ev (|iteratedDeriv k w t| ≤ d ^ 6 * w t)) :
    AllJetAt faint (w t) w t := by
  apply of_iter cd
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [iteratedDeriv_zero]
    exact .abs .rfl
  · exact .trans (.of_le (.of_forall (abs_nonneg _)) (h k hk)) (d_six.mul_left .rfl)

section
variable [Pace] [Span] [ti : Timing] [ok : GoodSpan]
include ti ok

theorem cd_W : Ev (ContDiff ℝ ∞ W) := Timing.smooth.mono fun h => h.2.2.2.1

theorem flow_W : Flow W where
  pos := .of_forall W_pos
  per := .of_forall W_periodic
  drift s t h := ⟨2, by norm_num, (Timing.drift s t h).mono fun e => by
    rw [abs_of_pos (W_pos _), abs_of_pos (W_pos _)]
    exact e.2.2.2.1⟩
  jet t := relative_jet cd_W t fun k hk =>
    (Timing.derivatives k hk).mono fun h => (h t).2.2.2.1
  rev t := relative_jet (cd_W.mono fun h => h.inv fun t => (W_pos t).ne') t fun k hk =>
    (Timing.derivatives k hk).mono fun h => (h t).2.2.2.2

theorem hinge_jet (t : Hy ℝ) : AllJetAt faint 1 hinge t :=
  of_iter (Timing.smooth.mono fun h => h.2.2.2.2.1) fun k =>
    .trans (.of_le (.of_forall (abs_nonneg _)) ((Timing.hinge_bound k).mono fun h => h t))
      (by price [])

end

/-! ### Compact shelter and drift -/

def hood [UIdx] (i : Pane) : Finset Pane :=
  Finset.univ.filter (fun j => arc (mark i) (mark j) ≤ d ^ (-3 : ℝ))

def guardSet [Span] [UIdx] : Finset Pane :=
  Finset.univ.filter (fun j => mark j < -(3 * L) ∨ tT + 2.8 * L < mark j)

theorem halo_close {i j : HPane} (h : Halo i j) :
    Ev (arc (mark i) (mark j) ≤ d ^ (-4 : ℝ)) := by
  unfold Halo at h
  price [h]

variable [GalaxyAPI]

theorem shelter_zero (i : HPane) (t : Hy ℝ)
    (h : ¬Ev (arc t (mark i) ≤ d ^ (-4 : ℝ))) :
    Ev (∀ᶠ u in 𝓝 t, shelter i u = 0) := by
  have h' : Ev (d ^ (-3 : ℝ) + 2 < arc t (mark i)) := by price [h]
  refine h'.mono fun ht => ?_
  filter_upwards [Metric.eventually_nhds_iff.mpr
    ⟨1, zero_lt_one, fun _ h => show arc t _ < 1 from (arc_le ..).trans_lt
      (by rwa [← Real.dist_eq, dist_comm])⟩] with u hu
  apply quiltFn_zero (s := hood i)
  intro j hj e
  have he := (Finset.mem_filter.mp e).2
  rw [arc_comm] at he
  linarith only [arc_triangle t u (mark i), arc_triangle u (mark j) (mark i), ht, hu, hj, he]

theorem shelter_jet (i : HPane) (t : Hy ℝ) : AllJetAt faint 1 (shelter i) t := by
  refine of_iter (.of_forall (quilt_shutter (hood i)).smooth) fun k => ?_
  obtain ⟨C, h⟩ := quiltFn_est k
  exact .trans (.of_le (.of_forall (abs_nonneg _)) (.of_forall (h (hood i) t))) (.const C)

variable [RoughAPI]

theorem shelter_coeff (i : HPane) : OnTime 1 (shelter i) :=
  (coeff_quiltFn faint (hood i)).re

theorem shield_coeff [Span] : OnTime 1 shield :=
  (coeff_quiltFn faint guardSet).re

theorem rim_coeff {w : Hy (ℝ → ℝ)} (hw : Flow w) (i : HPane) :
    OnTime 1 (rim w i) := by
  refine Coeff.of_time (hw.per.mono fun h =>
    (quilt_shutter (hood i)).periodic.mul (h.comp fun x => x / w (mark i))) ?_
  intro t
  by_cases h : Ev (arc t (mark i) ≤ d ^ (-4 : ℝ))
  · unfold rim
    simp only [div_eq_mul_inv]
    have hj := (hw.jet t).mono (faint.of_bound (hw.drift _ _ h))
    refine ((shelter_jet i t).mul (hj.mul (.const (.abs .rfl)))).mono ?_
    exact .of_ev_eq ((hw.at_pos (mark i)).mono fun h => by rw [one_mul, mul_inv_cancel₀ h.ne'])
  · refine AllJetAt.zero.congr ((shelter_zero i t h).mono fun hu => ?_)
    filter_upwards [hu] with u e using (by rw [rim, e, zero_mul])

theorem Flow.drifting {w : Hy (ℝ → ℝ)} (hw : Flow w)
    (h : ∀ t : Hy ℝ, w t ≲[faint] m ^ (-3 : ℝ)) : Drifting w where
  pos := hw.pos
  halo g := ⟨hw.drift _ _ (halo_close g), hw.drift _ _ (halo_close g.symm)⟩
  coeff := hw.coeff h
  rim_pos := rim_coeff hw
  rim_neg := rim_coeff hw.inv

theorem drift_W [Sparse] [Pace] [Timing] [Span] [GoodSpan] : Drifting W :=
  flow_W.drifting W_bound

/-! ### Halo equalities

Localization makes the local ratio calculus exact modulo negligible errors.
We use it even if the weight is tiny. -/

variable {I J : Type} [Fintype I] [Fintype J]

abbrev UnitBall (x : Hy (CField I)) := OBall coarse 1 x 1

abbrev Cost (w : Hy (ℝ → ℝ)) := Coeff coarse 1 fun p => w p.1

namespace Cost

omit [GalaxyAPI]
variable {w v : Hy (ℝ → ℝ)} {x : Hy (CField I)}

theorem of_time (h : OnTime 1 w) : Cost w :=
  h.mono_budget fc

theorem of_drift [Sparse] (h : Drifting w) : Cost w :=
  (h.coeff.mono_budget fc).mono ceiling_poly

theorem freeze (h : Cost w) (t : Hy ℝ) : Cost (fun _ => w t) :=
  .const (h.val (t, 1))

theorem op (h : Cost w) : OMB coarse 1 1 (clockMul (I := I) w) 1 :=
  h.ofReal.smooth_scalarOp.shift.l2

theorem ball (h : Cost w) (hx : UnitBall x) : UnitBall (clockMul w x) :=
  h.op.rbd.ap_one hx

theorem moot (h : Cost w) (hx : Moot x) : Moot (clockMul w x) := by
  simpa only [one_mul] using h.op.rbd.ap_right hx

variable [BaseAPI]

theorem apply (hw : Cost w) (hv : Cost v) (hx : UnitBall x) :
    Ev (clockMul w (clockMul v x) = clockMul (fun t => w t * v t) x) := by
  filter_upwards [(hw.op (I := I)).maps, (hv.op (I := I)).maps, hx.fits,
    hw.ofReal.mul_scalarOp (I := I) hv.ofReal]
    with _ hm hn hx eqn
  rw [← hm.mul_ap hn hx, eqn]
  simp only [clockMul, Complex.ofReal_mul]

theorem same {w' v' : Hy (ℝ → ℝ)}
    (hw : Cost w) (hv : Cost v) (hw' : Cost w') (hv' : Cost v') (hx : UnitBall x)
    (he : Ev (∀ t, w t * v t = w' t * v' t)) :
    Ev (clockMul w (clockMul v x) = clockMul w' (clockMul v' x)) := by
  filter_upwards [hw.apply hv hx, hw'.apply hv' hx, he] with _ h h' e
  rw [h, h', funext e]

omit [Request] [Design] [Scene] [Fintype I] [RoughAPI] in
theorem const_ap [Period] (r : ℝ) (x : CField I) :
    clockMul (fun _ => r) x = (r : ℂ) • x := by
  rw [clockMul, scalarOp_const, MatOp.smul_ap, MatOp.one_ap]

end Cost

variable {x : Hy (CField I)} {i : HPane}

omit [RoughAPI] in
theorem moot_quilt (hx : UnitBall x) (S : [UIdx] → Finset Pane)
    (h : ∀ j : HPane, Ev (j ∈ S) → Agree x 0 j) : Moot (quilt S x) := by
  have hc : Nat.cast S.card ≲[coarse] 1 :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (by simpa only [Pane, Fintype.card_fin]
        using S.card_le_univ)))) paneCount_coarse
  refine moot_of_agree_zero fun i =>
    (Agree.hsum (α := Pane) (by intro; infer_instance) S (fun j => tile j x)
      (fun _ => 0) hc (fun j e => agree_of_moot ?_)).congr
        (.of_forall (by intro; rw [quilt_sum, MatOp.sum_ap])) (.of_forall (Finset.sum_const_zero))
  simpa only [sub_zero] using (h j e).moot_tile (by simpa only [sub_zero] using hx.fits)

omit [RoughAPI] in
theorem under_shelter (hx : UnitBall x) (ha : Around x i) :
    Moot (x - clockMul (shelter i) x) := by
  refine (moot_quilt hx (hood i)ᶜ (fun j e => ha.away ?_)).congr (.of_forall ?_)
  · intro h
    unfold Halo at h
    have close : Ev (arc (mark i) (mark j) ≤ d ^ (-3 : ℝ)) := by price [h]
    obtain ⟨_, he, hc⟩ := (e.and close).exists
    exact Finset.mem_compl.mp he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  · intro
    rw [quilt_compl, MatOp.sub_ap, MatOp.one_ap]
    rfl

section
variable [Sparse] [BaseAPI] {w : Hy (ℝ → ℝ)}

theorem rim_on (hw : Drifting w) (hx : UnitBall x) (ha : Around x i) :
    Moot (clockMul w x - (w (mark i) : ℂ) • clockMul (rim w i) x) := by
  have c := Cost.of_drift hw
  refine (c.moot (under_shelter hx ha)).congr
    ((c.same (.of_time (shelter_coeff i)) (c.freeze (mark i)) (.of_time (hw.rim_pos i))
      hx (hw.pos.mono fun h t => ?_)).mono fun e => ?_)
  · rw [rim, mul_left_comm, mul_div_cancel₀ _ (h _).ne', mul_comm]
  · rw [map_sub, e, Cost.const_ap]

theorem rim_off (hw : Drifting w) (hx : UnitBall x) (ha : Around x i) :
    Moot (clockMul (rim (fun t => (w t)⁻¹) i) (clockMul w x) - (w (mark i) : ℂ) • x) := by
  have c := Cost.of_drift hw
  have cf := c.freeze (mark i)
  refine (cf.moot (under_shelter hx ha)).neg.congr
    ((cf.same (.of_time (shelter_coeff i)) (.of_time (hw.rim_neg i)) c hx
      (hw.pos.mono fun h t => ?_)).mono fun e => ?_)
  · rw [rim, inv_div_inv, mul_assoc, div_mul_cancel₀ _ (h _).ne', mul_comm]
  · rw [map_sub, e, neg_sub, Cost.const_ap]

end

/-! ### Where transport is available

An active halo stays away from the guard set. -/

section
variable [Span]

def Desert (i : HPane) : Prop := ¬ ∃ j, Active j ∧ Halo i j

section
omit [GalaxyAPI] [RoughAPI]

theorem desert {i j : HPane} (hi : Desert i) (h : Galaxy i j) : Desert j :=
  fun ⟨k, hk, e⟩ => hi ⟨k, hk, h.halo.trans e⟩

/-- Unwrap across a short arc in the interior. -/
theorem unwrap [UIdx] (hr : Room)
    {t u : ℝ} (hu : -(3 * L) ≤ u) (hu' : u ≤ tT + 2.8 * L)
    (h : arc t u ≤ 0.2 * L) :
    -(0.2 * L) ≤ fold t - u ∧ fold t - u ≤ 0.2 * L ∧ fold t ∈ hearth := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hh : fold (t - u) + u ∈ hearth :=
    ⟨by linarith only [hu, h₁, L_pos], by linarith only [hu', h₂]⟩
  have he : fold (fold (t - u) + u) = _ := hr.fold_eq hh
  rw [fold_fold_add, sub_add_cancel] at he
  rw [he, add_sub_cancel_right]
  exact ⟨h₁, h₂, hh⟩

theorem guard_desert [Pace] [Timing] [GoodSpan] (h : Ev (i ∈ guardSet)) : Desert i := by
  rintro ⟨j, hj, g⟩
  have c : Ev (d ^ (-4 : ℝ) ≤ 0.2 * L) := by unfold L; price []
  unfold Active at hj
  obtain ⟨_, hi, ⟨a, b⟩, hr, hc, h⟩ :=
    (h.and (hj.and (Timing.room.and (c.and (halo_close g))))).exists
  obtain ⟨h₁, h₂, -⟩ :=
    unwrap hr (by linarith only [a, L_pos]) (by linarith only [b, L_pos]) (h.trans hc)
  rw [fold_mark] at h₁ h₂
  rcases (Finset.mem_filter.mp hi).2 with e | e
  · linarith only [a, h₁, e, L_pos]
  · linarith only [b, h₂, e]

end

section
omit [RoughAPI]

theorem shield_off [Pace] [Timing] [GoodSpan] :
    Ev (∀ t, foldTime t ∉ hearth → shield t = 1) := by
  have c : Ev (1 ≤ 0.2 * L) := by unfold L; price []
  filter_upwards [c, Timing.room] with _ hc hr t ht
  apply quiltFn_one (s := guardSet)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra! e
  exact ht (unwrap hr e.1 e.2 (hi.le.trans hc)).2.2

omit [GalaxyAPI] [Fintype I] in
theorem quiet (ha : Alive x) (hi : Desert i) : Agree x 0 i :=
  agree_zero_iff.mpr fun _ h => ha _ (desert hi h)

theorem shield_kills [Pace] [Timing] [GoodSpan] (hx : UnitBall x) (ha : Alive x) :
    Moot (clockMul shield x) :=
  moot_quilt hx guardSet fun _ h => quiet ha (guard_desert h)

variable [BrightSky] {T : Hy (COp I J)}

omit [Span] in
theorem quiet_op (hx : UnitBall x) (ha : Agree x 0 i)
    (hT : Deep T) (hb : OMB coarse 1 1 T 1) :
    Moot (pane i (T x)) := by
  simpa only [map_zero, sub_zero] using
    (ha.op hT hb (by simpa only [sub_zero] using hx)).moot_pane

theorem alive_op (hx : UnitBall x) (ha : Alive x)
    (hT : Deep T) (hb : OMB coarse 1 1 T 1) :
    Alive (T x) :=
  fun _ hi => quiet_op hx (quiet ha hi) hT hb

theorem alive_high (hx : OBall coarse (full 2) x 1) (ha : Alive x)
    (hT : Deep T) (hb : OMB coarse (full 1) 1 T 1) :
    Alive (T x) := by
  intro i hi
  simpa only [map_zero, sub_zero] using
    ((quiet ha hi).op_high (a := .F) (r := 1) (s := 2) hT hb
      (by simpa only [sub_zero] using! hx) (by norm_num) (by norm_num)).moot_pane

end

variable [Sparse] [Pace] [ti : Timing] [ok : GoodSpan]
include ti ok

theorem significant_halo {j : HPane} (hi : Significant i) (h : Halo i j) :
    Significant j :=
  Budget.Bound.trans hi (coarse.of_bound (drift_W.halo h).1)

theorem warm_op [BrightSky] (hx : UnitBall x) (ha : Warm x)
    {T : Hy (COp I J)} (hT : Deep T) (hb : OMB coarse 1 1 T 1) :
    Warm (T x) :=
  fun _ hs hi => quiet_op hx (agree_zero_iff.mpr fun _ h =>
    ha _ (significant_halo hs h.halo) (desert hi h)) hT hb

theorem cost_W : Cost W := Cost.of_drift drift_W

variable [BrightSky] [BaseAPI]

theorem warm_weight (hx : UnitBall x) (ha : Warm x) : Alive (clockMul W x) := by
  intro i hi
  have cp : Cost (paneFn i) := (coeff_paneFn coarse i).re
  have h : Moot (clockMul W (pane i x)) := by
    by_cases hs : Significant i
    · exact cost_W.moot (ha i hs hi)
    have hp : UnitBall (pane i x) := cp.ball hx
    have hm := rim_on drift_W hp (near_pane i hx).around
    have he : Moot ((W (mark i) : ℂ) • clockMul (rim W i) (pane i x)) := by
      refine (((Cost.of_time (drift_W.rim_pos i)).ball hp).smul (s := W (mark i)) ?_).trans_rel ?_
      · simp only [Complex.norm_real]
        exact .abs .rfl
      · simpa only [mul_one] using (Budget.StrictBound.little hs)
    simpa only [sub_add_cancel] using hm.add he
  exact h.congr (cost_W.same cp cp cost_W hx (.of_forall fun _ => mul_comm ..))

/-! ### Derivative of the weight in the live region -/

def deviation [UIdx] (t : ℝ) : ℝ :=
  (W t)⁻¹ * deriv W t + (g * sigma + hinge t ^ 2)

section
omit [GalaxyAPI] [Sparse] [BrightSky] [BaseAPI]

omit [RoughAPI] in
theorem hinge_periodic : Ev (Function.Periodic hinge Yperiod) :=
  Timing.smooth.mono fun h => h.2.2.2.2.2

theorem hinge_time : OnTime 1 hinge :=
  Coeff.of_time hinge_periodic hinge_jet

theorem dev_cost : Cost deviation := by
  have c : OnTime 1 (fun _ => g * sigma) := .const (by price [Timing.rates])
  have h1 := c.add ((hinge_time.pow 2).mono (by simp only [one_pow]; exact .rfl))
  have h2 : OnTime 1 (fun t => (W t)⁻¹ * deriv W t) := by
    simpa only [inv_inv] using flow_W.inv.log
  exact .of_time (h2.add h1)

omit [RoughAPI] in
theorem dev_zero : Ev (∀ t, foldTime t ∈ hearth → deviation t = 0) := by
  filter_upwards [Timing.deriv_W, hinge_periodic] with _ he hp t ht
  change fold t ∈ hearth at ht
  have h := he _ ht
  rw [periodic_fold (per_deriv W_periodic), periodic_fold hp, periodic_fold W_periodic] at h
  rw [deviation, h, mul_left_comm, inv_mul_cancel₀ (W_pos _).ne', mul_one, neg_add_cancel]

end

omit [Sparse] [BrightSky] in
theorem dev_kills (hx : UnitBall x) (ha : Alive x) : Moot (clockMul deviation x) := by
  refine (dev_cost.moot (shield_kills hx ha)).congr ?_
  filter_upwards [dev_zero, shield_off, dev_cost.apply (.of_time shield_coeff) hx] with _ hd hs e
  have he : (fun t => deviation t * shield t) = deviation := funext fun t => by
    by_cases h : foldTime t ∈ hearth
    · rw [hd t h, zero_mul]
    · rw [hs t h, mul_one]
  rw [e, he]

theorem warm_deriv (hx : UnitBall x) (ha : Warm x) :
    Moot (clockMul (fun t => deriv W t + (g * sigma + hinge t ^ 2) * W t) x) := by
  refine (dev_kills (cost_W.ball hx) (warm_weight hx ha)).congr
    ((dev_cost.apply cost_W hx).mono fun e => e.trans ?_)
  exact congrArg (fun w => clockMul w x) (funext fun t => by
    rw [deviation, add_mul, mul_right_comm, inv_mul_cancel₀ (W_pos _).ne', one_mul])

end

variable [Sparse] [Pace] [Timing] [BrightSky] [BaseAPI]

public theorem provide : RatioAPI where
  axes := axes
  boot_axes := boot_axes
  axle_toll s a t := toll_inv (axle_low s a t)
  axle_wheel := axle_wheel
  axle_lt := axle_lt
  wheel_lt := wheel_lt
  seam_lt := seam_lt
  axle_lt_boot := axle_lt_boot
  wheel_lt_boot := wheel_lt_boot
  boot_lt_seam := boot_lt_seam
  seam_lt_P := seam_lt_P
  low_lt_axle := low_lt_axle
  axle_lt_high := axle_lt_high
  P_wheel := P_wheel
  axle_flow s a := (flow_axle s a).drifting fun t =>
    (axle_wheel s a t).trans (wheel_bound s a t)
  wheel_flow s a := (flow_wheel s a).drifting (wheel_bound s a)
  seam_flow a := (flow_seam a).drifting (seam_bound a)
  W_flow := drift_W
  P_flow := flow_P.drifting P_bound
  axle_inv s a := (flow_axle s a).inv.drifting fun t =>
    (toll_inv (axle_low s a t)).trans toll_bound
  wheel_inv s a := (flow_wheel s a).inv.drifting fun t =>
    (toll_inv ((axle_low s a t).trans (axle_wheel s a t))).trans toll_bound
  axle_coeff s a := (flow_axle s a).inv.coeff fun t => toll_inv (axle_low s a t)
  wheel_coeff s a := (flow_wheel s a).inv.coeff fun t =>
    toll_inv ((axle_low s a t).trans (axle_wheel s a t))
  axle_sharp hs a := (flow_axle _ a).inv.coeff fun t => N_inv (axle_N hs a t)
  wheel_sharp hs a := (flow_wheel _ a).inv.coeff fun t =>
    N_inv ((axle_N hs a t).trans (axle_wheel _ a t))
  axle_log s a := (flow_axle s a).log
  wheel_log s a := (flow_wheel s a).log
  axle_ratio s a := (flow_axle s a).ratio (flow_wheel s a) (axle_wheel s a)
  rim_on := fun hw => fun hx ha => rim_on hw hx ha
  rim_off := fun hw => fun hx ha => rim_off hw hx ha
  significant_halo := significant_halo
  hinge_coeff := hinge_time
  shelter_coeff := shelter_coeff
  shield_coeff := shield_coeff
  shield_off := shield_off
  shield_kills := shield_kills
  warm_weight := warm_weight
  warm_deriv := warm_deriv
  warm_op := fun hx ha => fun h hb => warm_op hx ha h hb
  alive_op := fun hx ha => fun h hb => alive_op hx ha h hb
  alive_high := fun hx ha => fun h hb => alive_high hx ha h hb

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Stretch.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Stretch
