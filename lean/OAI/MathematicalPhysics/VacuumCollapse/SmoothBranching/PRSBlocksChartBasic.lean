module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Paired chambers: transitions and metrics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace PRS
open SmoothBranching.Extensions
open Cyl _root_.Set Real
open scoped Topology _root_.ContDiff

open _root_.Filter World

/-! ## Symmetries of the cylinder -/

variable {p : V 4} {b : Bool}

open Mirror

@[simp] theorem turn_turn (b : Bool) (p : V 4) : turn b (turn b p) = p := by
  cases b
  · rfl
  · exact rev_rev p

theorem turn_injective (b : Bool) : Function.Injective (turn b) :=
  Function.Involutive.injective (turn_turn b)

@[simp] theorem turn_zero (b : Bool) : turn b 0 = 0 := by
  cases b
  · rfl
  · simp [turn, rev]

@[simp] theorem turn_mem : turn b p ∈ X ↔ p ∈ X := by
  change turn b p ≠ 0 ↔ p ≠ 0
  exact not_congr <| (iff_of_eq (congrArg (turn b p = ·) (turn_zero b).symm)).trans
    (turn_injective b).eq_iff

theorem turn_time (b : Bool) (p : V 4) : turn b p 0 = if b then -p 0 else p 0 := by
  cases b
  · rfl
  · exact time_rev p

@[simp] theorem sp_turn_zero : sp (turn b p) = 0 ↔ sp p = 0 := by
  cases b
  · rfl
  · exact space_rev_zero p

theorem turn_exp_smul (b : Bool) (a : ℝ) (p : V 4) :
    turn b (exp a • p) = exp a • turn b p := by
  cases b
  · rfl
  · exact rev_smul a p

theorem turn_smul (b : Bool) {a : ℝ} (ha : 0 < a) (p : V 4) :
    turn b (a • p) = a • turn b p := by rw [← exp_log ha, turn_exp_smul]

theorem turn_dy (b : Bool) (j : ℤ) (p : V 4) : turn b (dy j p) = dy j (turn b p) :=
  turn_smul b (by positivity) _

theorem contDiffAt_turn (b : Bool) (hp : p ∈ X) : ContDiffAt ℝ ∞ (turn b) p := by
  cases b
  · exact contDiffAt_id
  · exact cd_rev hp

theorem port_false : port false = domI := rfl

theorem port_true : port true = domD := Set.ext rev_mem_domI

theorem port_subset (b : Bool) : port b ⊆ X :=
  fun _ hp => turn_mem.mp (domI_subset_X hp)

theorem isOpen_port (b : Bool) : IsOpen (port b) := by
  cases b
  · exact isOpen_domI
  · exact port_true.symm ▸ isOpen_domD

theorem into_mem (b : Bool) (u : V 4) : into b u ∈ port b := by
  change turn b (turn b _) ∈ domI
  rw [turn_turn]
  exact ofI_mem u

theorem into_ne (b : Bool) (u : V 4) : into b u ≠ 0 :=
  port_subset b (into_mem b u)

@[simp] theorem outof_into (b : Bool) (u : V 4) : outof b (into b u) = u := by
  rw [outof, into, turn_turn, toI_ofI]

theorem into_outof (hp : p ∈ port b) : into b (outof b p) = p := by
  rw [into, outof, ofI_toI hp, turn_turn]

theorem into_injective (b : Bool) : Function.Injective (into b) :=
  Function.LeftInverse.injective (outof_into b)

theorem contDiff_into (b : Bool) : ContDiff ℝ ∞ (into b) :=
  contDiff_iff_contDiffAt.mpr fun u =>
    (contDiffAt_turn b (ofI_ne u)).comp u contDiff_ofI.contDiffAt

theorem contDiffAt_outof (hp : p ∈ port b) : ContDiffAt ℝ ∞ (outof b) p :=
  (contDiffAt_toI hp).comp p (contDiffAt_turn b (port_subset b hp))

theorem into_shift (b : Bool) (u : V 4) (a : ℝ) :
    into b (u + tx a 0) = exp (-a) • into b u := by
  rw [into, into, ← turn_exp_smul]
  exact congrArg (turn b) (by simpa using place_shift .i u a)

theorem outof_exp_smul (hp : p ∈ port b) (a : ℝ) :
    outof b (exp a • p) = outof b p - tx a 0 := by
  rw [outof, turn_exp_smul, toI_exp_smul hp, outof]
  conv_rhs => lhs; rw [← tx_sp (toI _)]
  rw [← tx_sub, sub_zero]

theorem smul_mem_port (b : Bool) {a : ℝ} (ha : 0 < a) (p : V 4) :
    a • p ∈ port b ↔ p ∈ port b := by
  have e : a * turn b p 0 < 0 ↔ turn b p 0 < 0 := by
    rw [← mul_zero a, mul_lt_mul_iff_right₀ ha, mul_zero]
  simp [port, domI, turn_smul _ ha, sp_smul, ha.ne', e]

/-- Full transition, also off the collars. -/
def across (u : V 4) : V 4 :=
  tx (u 0 - Mirror.shift (rI (sp u))) (Mirror.flip (sp u))

variable {u : V 4} {x : V 3}

theorem turn_not (b : Bool) (p : V 4) :
    turn (!b) p = turn true (turn b p) := by
  cases b
  · rfl
  · rw [turn_turn]; rfl

theorem turn_rim_time (b : Bool) (u : V 4) :
    turn b (into b u) 0 = ofI u 0 := by rw [into, turn_turn]

theorem into_not (b : Bool) (u : V 4) : into (!b) u = turn true (into b u) :=
  turn_not ..

theorem into_other (b : Bool) (h : sp u ≠ 0) :
    into (!b) (across u) = into b u := by
  rw [into, across, ← rev_ofI_tx _ h, tx_sp]
  cases b
  · exact rev_rev _
  · rfl

theorem into_mem_other :
    into b u ∈ port (!b) ↔ sp u ≠ 0 := by
  change turn (!b) (turn b (ofI u)) ∈ domI ↔ _
  rw [turn_not, turn_turn]
  change ofI u ∈ port true ↔ _
  rw [port_true]
  have e : sp (ofI u) = 0 ↔ sp u = 0 := by simp
  exact ⟨fun h hx => by
    have hp := ofI_mem u
    rw [domD, mem_ofPred, ne_eq, e] at h
    rw [domI, mem_ofPred, ne_eq, e] at hp
    exact lt_asymm (h.resolve_left (not_not.mpr hx)) (hp.resolve_left (not_not.mpr hx)),
    fun hx => Or.inl (fun hz => hx (e.mp hz))⟩

theorem outof_into_other (b : Bool) (h : sp u ≠ 0) :
    outof (!b) (into b u) = across u := by rw [← into_other _ h, outof_into]

theorem contDiffAt_across (h : sp u ≠ 0) : ContDiffAt ℝ ∞ across u := by
  have he : across =ᶠ[𝓝 u] (outof true ∘ into false) := by
    filter_upwards [continuous_sp.continuousAt.eventually_ne h] with v hv
    exact (outof_into_other false hv).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  have hm : into false u ∈ port (!false) := into_mem_other.mpr h
  exact (contDiffAt_outof hm).comp u (contDiff_into false).contDiffAt

/-! ## Radial transition -/

namespace Mirror

def clock (r : ℝ) := 100 * log (8*r)
def dual (r : ℝ) := radiusAt (swap (clock r))

variable {r a : ℝ}

theorem radiusAt_clock (hr : 0 < r) : radiusAt (clock r) = r := by
  rw [radiusAt, clock, rim, mul_div_cancel_left₀ _ (by norm_num), exp_log (by positivity)]
  ring

theorem clock_radiusAt (a : ℝ) : clock (radiusAt a) = a :=
  radiusAt_strictMono.injective (radiusAt_clock (radiusAt_pos a))

theorem dual_pos (r : ℝ) : 0 < dual r := radiusAt_pos _

theorem dual_dual (hr : 0 < r) : dual (dual r) = r := by
  rw [dual, dual, clock_radiusAt, swap_swap, radiusAt_clock hr]

theorem dual_anti : StrictAntiOn dual (Ioi 0) :=
  fun _ hx _ hy h => radiusAt_strictMono (swap_anti (radiusAt_strictMono.lt_iff_lt.mp
    (by rwa [radiusAt_clock hx, radiusAt_clock hy])))

theorem rad_across (h : sp u ≠ 0) :
    rad (sp (across u)) = dual (rad (sp u)) := by
  rw [across, sp_tx, ← radiusAt_rI (flip_zero.not.mpr h), rI_flip h]
  rfl

theorem cd_dual (hr : 0 < r) : ContDiffAt ℝ ∞ dual r := by
  have h : ContDiffAt ℝ ∞ clock r :=
    contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).log
      (show 8*r ≠ 0 by positivity))
  have g : ContDiff ℝ ∞ radiusAt := by unfold radiusAt; fun_prop
  exact g.contDiffAt.comp r (cd_swap.contDiffAt.comp r h)

theorem dual_deriv_neg (hr : 0 < r) : deriv dual r < 0 := by
  have hd : ∀ {a}, 0 < a → DifferentiableAt ℝ dual a :=
    fun h => (cd_dual h).differentiableAt (by simp)
  have he : (dual ∘ dual) =ᶠ[𝓝 r] id :=
    (lt_mem_nhds hr).mono fun _ h => dual_dual h
  have e := he.deriv_eq
  rw [deriv_id, deriv_comp r (hd (dual_pos r)) (hd hr)] at e
  have h := dual_anti.antitoneOn.derivWithin_nonpos (x := r)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hr)] at h
  exact lt_of_le_of_ne h (by intro hz; rw [hz, mul_zero] at e; exact zero_ne_one e)

theorem clock_collar_low (hr : 0.110 ≤ r) : -14 ≤ clock r := by
  rw [← radiusAt_strictMono.le_iff_le, radiusAt_clock (by linarith)]
  apply le_trans _ hr
  rw [radiusAt, rim, neg_div, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (14/100)]

theorem clock_collar (hr : r ∈ Icc 0.110 0.1425) :
    clock r ∈ Icc (-14) 14 := by
  rcases hr with ⟨hl, hu⟩
  refine ⟨clock_collar_low hl, ?_⟩
  rw [← radiusAt_strictMono.le_iff_le, radiusAt_clock (by linarith)]
  refine hu.trans ?_
  rw [radiusAt, rim]
  linarith only [add_one_le_exp (14/100)]

theorem dual_collar (hr : r ∈ Icc 0.110 0.1425) :
    dual r = 0.125^2/r := by
  rw [dual, swap_center (clock_collar hr).1 (clock_collar hr).2]
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  conv_rhs => rhs; rw [← radiusAt_clock hr0]
  unfold radiusAt rim
  rw [neg_div, exp_neg]
  field_simp
  ring

theorem dual_rim : dual 0.125 = 0.125 := by
  rw [dual_collar (by constructor <;> norm_num)]; norm_num

theorem dual_rear : 0.104 < dual 0.211 := by
  have h : clock 0.211 < 60 := by
    rw [← radiusAt_strictMono.lt_iff_lt, radiusAt_clock (by norm_num), radiusAt, rim]
    linarith only [quadratic_le_exp_of_nonneg (show 0 ≤ (60:ℝ)/100 by norm_num)]
  apply lt_trans _ (radiusAt_strictMono (swap_anti h))
  have e : swap 60 = -16.6 :=
    speed_mono.injective (by rw [speed_swap, speed_sixty, speed_left (by norm_num)])
  rw [e, radiusAt, rim]
  linarith only [add_one_le_exp (-16.6/100)]

end Mirror

variable {r : ℝ}

theorem across_zero (h : 0.110 ≤ rad (sp u)) :
    across u 0 = u 0 - rI (sp u) := by
  rw [across, tx_zero, shift_right (w := rI (sp u)) (clock_collar_low h)]

theorem across_collar (h : rad (sp u) ∈ Icc 0.110 0.1425) :
    across u =
    tx (u 0 - rI (sp u)) ((0.125^2 / rad (sp u)^2) • sp u) := by
  have hr : 0 < rad (sp u) := lt_of_lt_of_le (by norm_num) h.1
  have e := rad_across (rad_pos_iff.mp hr)
  rw [across, sp_tx, dual_collar h, Mirror.flip, rad_smul, abs_of_pos (exp_pos _),
    ← eq_div_iff hr.ne'] at e
  rw [across, shift_right (w := rI (sp u)) (clock_collar_low h.1), Mirror.flip, e,
    div_div, sq (rad _)]

theorem rad_across_collar (h : rad (sp u) ∈ Icc 0.110 0.1425) :
    rad (sp (across u)) = 0.125^2/rad (sp u) := by
  have hr : 0 < rad (sp u) := lt_of_lt_of_le (by norm_num) h.1
  rw [rad_across (rad_pos_iff.mp hr), dual_collar h]

theorem other_le_dual (hr : 0 < r) (b : Bool) (u : V 4) :
    (into b u ∈ port (!b) ∧ rad (sp (outof (!b) (into b u))) ≤ r) ↔
      dual r ≤ rad (sp u) := by
  rw [into_mem_other]
  by_cases h : sp u = 0
  · simp [h, (dual_pos r).not_ge]
  rw [and_iff_right h, outof_into_other _ h, rad_across h,
      ← dual_anti.le_iff_ge (rad_pos_iff.mpr h) (dual_pos r), dual_dual hr]

theorem other_lt_dual (hr : 0 < r) (b : Bool) (u : V 4) :
    (into b u ∈ port (!b) ∧ rad (sp (outof (!b) (into b u))) < r) ↔
      dual r < rad (sp u) := by
  rw [into_mem_other]
  by_cases h : sp u = 0
  · simp [h, (dual_pos r).not_gt]
  rw [and_iff_right h, outof_into_other _ h, rad_across h,
      ← dual_anti.lt_iff_gt (rad_pos_iff.mpr h) (dual_pos r), dual_dual hr]

theorem other_le (hr : r ∈ Icc 0.110 0.1425) (b : Bool) (u : V 4) :
    (into b u ∈ port (!b) ∧ rad (sp (outof (!b) (into b u))) ≤ r) ↔
      0.125^2/r ≤ rad (sp u) := by
  rw [other_le_dual (lt_of_lt_of_le (by norm_num) hr.1), dual_collar hr]

theorem other_lt (hr : r ∈ Icc 0.110 0.1425) (b : Bool) (u : V 4) :
    (into b u ∈ port (!b) ∧ rad (sp (outof (!b) (into b u))) < r) ↔
      0.125^2/r < rad (sp u) := by
  rw [other_lt_dual (lt_of_lt_of_le (by norm_num) hr.1), dual_collar hr]

/-! ## Rim and axes -/

theorem Mirror.qI_zero : qI 0 = 0 := by rw [qI, blend_zero, exp_zero]; norm_num

theorem Mirror.qI_sign (w : ℝ) :
    (qI w ≤ 0 ↔ w ≤ 0) ∧ (qI w < 0 ↔ w < 0) := by
  rcases lt_trichotomy w 0 with h | h | h
  · have hn : qI w < 0 := by
      have hb : blend w ≤ 1/2 := (monotone_blend h.le).trans_eq blend_zero
      unfold qI
      linarith only [hb, mul_le_mul_of_nonneg_right hb (exp_pos w).le,
        exp_lt_one_iff.mpr h]
    exact ⟨iff_of_true hn.le h.le, iff_of_true hn h⟩
  · rw [h, qI_zero]; exact ⟨.rfl, .rfl⟩
  · have hp : 0 < qI w := by
      have hb : 1/2 ≤ blend w := blend_zero ▸ (monotone_blend h.le)
      unfold qI
      linarith only [hb, mul_le_mul_of_nonneg_right hb (exp_pos w).le,
        one_lt_exp_iff.mpr h]
    exact ⟨iff_of_false hp.not_ge h.not_ge, iff_of_false hp.not_gt h.not_gt⟩

theorem ofI_sign (u : V 4) :
    (ofI u 0 ≤ 0 ↔ rad (sp u) ≤ 0.125) ∧
    (ofI u 0 < 0 ↔ rad (sp u) < 0.125) := by
  rw [← tx_sp u, sp_tx]
  by_cases h : sp u = 0
  · rw [h, ofI_axis, tx_zero]
    norm_num [exp_pos, (exp_pos _).le]
  · rw [ofI_tx _ h, Pi.smul_apply, tx_zero, smul_eq_mul,
        ← radiusAt_rI h, show (0.125:ℝ) = radiusAt 0 by rw [radiusAt_zero]; norm_num [rim],
        radiusAt_strictMono.le_iff_le, radiusAt_strictMono.lt_iff_lt]
    constructor
    · rw [← (qI_sign (rI (sp u))).1]
      simpa only [mul_zero] using
        (mul_le_mul_iff_right₀ (exp_pos (-u 0)) (b := qI (rI (sp u))) (c := 0))
    · rw [← (qI_sign (rI (sp u))).2]
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ (exp_pos (-u 0)) (b := qI (rI (sp u))) (c := 0))

theorem own_port (hp : p ∈ X) (hq : turn b p 0 ≤ 0) : p ∈ port b := by
  rcases hq.lt_or_eq with hn | he
  · exact Or.inr hn
  · left; intro hz
    have hz0 := tx_sp (turn b p)
    rw [hz, he] at hz0
    exact turn_mem.mpr hp (by simpa using hz0.symm)

theorem own (hp : p ∈ X) :
    (p ∈ port b ∧ rad (sp (outof b p)) ≤ 0.125) ↔ turn b p 0 ≤ 0 := by
  rw [← (ofI_sign _).1]
  exact ⟨fun ⟨hm, h⟩ => (ofI_toI hm ▸ h),
    fun h => ⟨own_port hp h, by rw [outof, ofI_toI (own_port hp h)]; exact h⟩⟩

theorem own_exists (hp : p ∈ X) :
    ∃ b, p ∈ port b ∧ rad (sp (outof b p)) ≤ 0.125 := by
  rcases le_total (p 0) 0 with h | h
  · exact ⟨false, (own hp).mpr h⟩
  · exact ⟨true, (own hp).mpr (by simpa [turn_time] using h)⟩

theorem across_rim (hu : rad (sp u) = 0.125) : across u = u := by
  rw [across_collar (by rw [hu]; constructor <;> norm_num), hu, rI, hu]
  norm_num

theorem into_rim (b : Bool) (hu : rad (sp u) = 0.125) :
    into b u = tx 0 (exp (-u 0) • sp u) := by
  have hx : sp u ≠ 0 := rad_pos_iff.mp (by rw [hu]; norm_num)
  have e : into false u = tx 0 (exp (-u 0) • sp u) := by
    have ht := ofI_sign u
    rw [hu] at ht
    have hz : ofI u 0 = 0 := le_antisymm (ht.1.mpr le_rfl)
      (not_lt.mp (mt ht.2.mp (lt_irrefl _)))
    change ofI u = _
    rw [← sp_ofI, ← hz, tx_sp]
  cases b
  · exact e
  · rw [← into_other false hx, across_rim hu] at e; exact e

theorem into_axis (b : Bool) (τ : ℝ) :
    into b (tx τ 0) = tx (if b then exp (-τ) else - exp (-τ)) 0 := by
  cases b <;> simp [into, turn, rev]

private theorem rim_rate (hx : x ≠ 0)
    (h : |qI (rI x)| ≤ rad x) : rI x ∈ Icc (-1/2) (1/2) := by
  constructor
  · by_contra! hn
    rw [qI_left hn.le, abs_neg, abs_one, ← radiusAt_rI hx] at h
    have := radiusAt_strictMono (hn.trans (by norm_num : (-1:ℝ)/2 < 0))
    rw [radiusAt_zero, rim] at this
    linarith
  · by_contra! hn
    rw [qI_right hn.le, abs_of_pos (exp_pos _), ← radiusAt_rI hx, radiusAt, rim] at h
    exact not_lt.mpr h <| lt_trans
      (mul_lt_of_lt_one_left (exp_pos _) (by norm_num))
      (exp_lt_exp.mpr (by linarith))

private theorem near_rim_one (hx : x ≠ 0)
    (h : rI x ∈ Icc (-1/2) (1/2)) : rad x ∈ Icc 0.124 0.126 := by
  rw [← radiusAt_rI hx]
  constructor
  · apply le_trans _ (radiusAt_strictMono.monotone h.1)
    rw [radiusAt, rim]
    linarith only [add_one_le_exp (-1/2/100)]
  · apply le_trans (radiusAt_strictMono.monotone h.2)
    rw [radiusAt, rim]
    calc
      _ ≤ (1:ℝ) /8 * (1/(1 - 1/2/100)) :=
        mul_le_mul_of_nonneg_left (exp_bound_div_one_sub_of_interval
          (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ _ := by norm_num

theorem near_rim (hp : p ∈ X) (hq : |p 0| ≤ rad (sp p)) (b : Bool) :
    p ∈ port b ∧ rad (sp (outof b p)) ∈ Icc 0.124 0.126 := by
  have h : sp p ≠ 0 := by
    intro hz
    rw [hz, rad_zero] at hq
    exact hp (by rw [← tx_sp p, hz, abs_nonpos_iff.mp hq]; simp)
  obtain ⟨τ, x, hx, rfl⟩ := split_off h
  have h1 : rI x ∈ Icc (-1/2) (1/2) := by
    rw [ofI_tx _ hx, sp_smul, sp_tx, Pi.smul_apply, tx_zero, rad_smul,
        smul_eq_mul, abs_mul, abs_of_pos (exp_pos _),
        mul_le_mul_iff_right₀ (exp_pos _)] at hq
    exact rim_rate hx hq
  change into false (tx τ x) ∈ _ ∧ rad (sp (outof b (into false (tx τ x)))) ∈ _
  cases b
  · rw [outof_into, sp_tx]
    exact ⟨into_mem .., near_rim_one hx h1⟩
  · rw [← into_other _ (by simpa using hx)]
    refine ⟨into_mem .., ?_⟩
    simp only [Bool.not_false, outof_into, across, sp_tx]
    apply near_rim_one (flip_zero.not.mpr hx)
    rcases h1 with ⟨hl, hu⟩
    rw [rI_flip hx, swap_center (by linarith) (by linarith)]
    constructor <;> linarith

private theorem small_clock_radius : exp (-90) ≤ radiusAt (swap 61) := by
  have e : swap 61 = -(99 * 61) :=
    speed_mono.injective (by rw [speed_swap, speed_right le_rfl, speed_left (by norm_num)])
  rw [e, radiusAt, rim]
  have h : 8 ≤ exp (-(99*61)/100 - -90) :=
    le_trans (by norm_num) (add_one_le_exp _)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
  linarith

theorem into_near_axis (b : Bool) (τ : ℝ) (hx : rad x ≤ exp (-90)) :
    into b (tx τ x) = tx (if b then exp (-τ) else -exp (-τ)) (exp (-τ) • x) := by
  have hl := hx.trans small_clock_radius
  have hc : rad x ≤ radiusAt (-1/2) := by
    refine hl.trans (radiusAt_strictMono.monotone ?_)
    apply speed_mono.le_iff_le.mp
    rw [speed_swap, speed_right le_rfl, speed_left (by norm_num)]; norm_num
  have e : ofI (tx τ x) = tx (-exp (-τ)) (exp (-τ) • x) := by
    rw [ofI_left (by rw [sp_tx]; exact hc), tx_zero, sp_tx, ← tx_smul]
    simp
  cases b
  · exact e
  · change rev (ofI _) = _
    rw [rev_left _ hl, e, timeFlip]
    simp

theorem turn_axis (hq : rad (sp p) ≤ exp (-90) * |p 0|) :
    turn true p = tx (-p 0) (sp p) := by
  by_cases hz : p 0 = 0
  · rw [hz, abs_zero, mul_zero] at hq
    have h := rad_eq_zero.mp (le_antisymm hq (rad_nonneg _))
    simp [turn, rev, h]
  · let b := decide (0 < p 0)
    let x := |p 0|⁻¹ • sp p
    let τ := -log |p 0|
    have hq0 := abs_pos.mpr hz
    have he : exp (-τ) = |p 0| := by rw [neg_neg, exp_log hq0]
    have hx : rad x ≤ exp (-90) := by
      rw [rad_smul, abs_of_pos (inv_pos.mpr hq0), inv_mul_le_iff₀ hq0, mul_comm]
      exact hq
    have hsp : exp (-τ) • x = sp p := by rw [he, smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
    have ht : (if b then exp (-τ) else -exp (-τ)) = p 0 := by
      rw [he]
      by_cases h : 0 < p 0
      · simp [b, h, abs_of_pos h]
      · simp [b, h, abs_of_nonpos (not_lt.mp h)]
    have hp : into b (tx τ x) = p := by rw [into_near_axis _ _ hx, hsp, ht, tx_sp]
    conv_lhs => rw [← hp, ← into_not, into_near_axis _ _ hx, hsp]
    rw [← ht]
    cases b <;> simp

/-! ## Metrics -/

open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {g : Fabric}

theorem diff_turn (b : Bool) (hp : p ∈ X) : DifferentiableAt ℝ (turn b) p :=
  (contDiffAt_turn b hp).differentiableAt (by simp)

theorem diff_into (b : Bool) (u : V 4) : DifferentiableAt ℝ (into b) u :=
  (contDiff_into b).differentiable (by simp) u

theorem jac_turn_turn (b : Bool) (hp : p ∈ X) :
    jacmat (turn b) (turn b p) * jacmat (turn b) p = 1 := by
  rw [← jacmat_comp (diff_turn b (turn_mem.mpr hp)) (diff_turn _ hp),
      show turn b ∘ turn b = id from funext (turn_turn b), jacmat_id]

theorem jac_turn_det (b : Bool) (hp : p ∈ X) : (jacmat (turn b) p).det ≠ 0 := by
  intro hz
  apply one_ne_zero (α := ℝ)
  rw [← Matrix.det_one (n := Fin 4), ← jac_turn_turn b hp, Matrix.det_mul, hz, mul_zero]

theorem jac_into (b : Bool) (u : V 4) :
    jacmat (into b) u = jacmat (turn b) (ofI u) * jacmat ofI u :=
  jacmat_comp (diff_turn b (ofI_ne u)) (contDiff_ofI.differentiable (by simp) u)

theorem jac_into_det (b : Bool) (u : V 4) : (jacmat (into b) u).det ≠ 0 := by
  rw [jac_into, Matrix.det_mul]
  exact mul_ne_zero (jac_turn_det b (ofI_ne _)) (jac_place_det .i u)

theorem jac_turn_smul (b : Bool) {a : ℝ} (ha : 0 < a) (p : V 4) :
    jacmat (turn b) (a • p) = jacmat (turn b) p := by
  have e := fderiv_comp_smul (f := turn b) (x := p) a
  rw [show (fun x => turn b (a • x)) = a • turn b from funext (turn_smul b ha),
      fderiv_const_smul_field, Pi.smul_apply] at e
  have d := smul_right_injective _ ha.ne' e.symm
  ext
  unfold jacmat pd
  rw [d]

theorem met_face (b : Bool) (g : Fabric) (hp : p ∈ X) :
    met (face b g) p = pull (met g (turn b p)) (jacmat (turn b) p) := by
  cases b with
  | false => rw [turn, jacmat_id, pull_one]; rfl
  | true =>
    rw [met, face]
    dsimp only
    rw [ite_eq_right (show p ≠ 0 from hp)]
    exact EAlg.mat_ten_of_isSymm ((met_symm _ _).pull _)

theorem pull_into (b : Bool) (g : Fabric) (u : V 4) :
    pull (met g (into b u)) (jacmat (into b) u) =
    exp (-2 * u 0) • gi (face b g) u := by
  rw [show -2*u 0 = 2*scaleLog .i u by simp [scaleLog], gi, exp_back, Coord.pullback,
    jac_into, pull_mul, into, ← met_face _ _ (ofI_ne u)]

@[simp] theorem face_at_zero (b : Bool) (g : Fabric) : face b g 0 = g 0 := by
  cases b <;> simp [face]

@[simp] theorem face_face (b : Bool) (g : Fabric) : face b (face b g) = g := by
  funext p
  by_cases hp : p = 0
  · simp [hp]
  · apply EAlg.mat_injective
    change met _ _ = met g p
    rw [met_face _ _ hp, met_face _ _ (turn_mem.mpr hp),
        ← pull_mul, jac_turn_turn b hp, pull_one, turn_turn]

theorem face_smul_coord (b : Bool) (g : Fabric) {a : ℝ} (ha : 0 < a) (p : V 4) :
    face b g (a • p) = face b (fun x => g (a • x)) p := by
  by_cases hp : p = 0
  · simp [hp]
  · apply EAlg.mat_injective
    change met _ _ = met _ _
    rw [met_face _ _ (smul_ne_zero ha.ne' hp), met_face _ _ hp,
        turn_smul b ha, jac_turn_smul b ha]
    rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Echo.face {k : ℕ} (h : Echo k g) (b : Bool) :
    Echo k (face b g) := by
  intro p
  unfold dy
  rw [face_smul_coord _ _ (by positivity)]
  exact congrArg (fun g => SmoothBranching.PRS.face b g p) (funext h)

/-- Formula on the puncture. -/
theorem face_apply (b : Bool) (g : Fabric) (hp : p ∈ X) :
    face b g p =
      EAlg.ten (pull (EAlg.mat (g (turn b p))) (jacmat (turn b) p)) := by
  exact ((congrArg EAlg.ten (met_face b g hp)).symm.trans (EAlg.ten_mat _)).symm

theorem face_add (b : Bool) (g h : Fabric) : face b (g+h) = face b g + face b h := by
  funext p
  by_cases hp : p = 0
  · simp [hp]
  · simp only [Pi.add_apply, face_apply _ _ hp, map_add, add_pull]

theorem face_smul (b : Bool) (a : ℝ) (g : Fabric) :
    face b (a • g) = a • face b g := by
  funext p
  by_cases hp : p = 0
  · simp [hp]
  · simp only [Pi.smul_apply, face_apply _ _ hp, map_smul, smul_pull]

theorem face_sub (b : Bool) (g h : Fabric) : face b (g-h) = face b g - face b h := by
  rw [eq_sub_iff_add_eq, ← face_add, sub_add_cancel]

/-! ### Regularity -/

variable {ι : Type*} {L : Filter ι} {k : ℕ∞ω} {gg : ι → Fabric}

theorem tendsCAt_face (hk : k ≤ ∞) (hp : p ∈ X) (h : TendsCAt k L gg g (turn b p)) :
    TendsCAt k L (fun i => face b (gg i)) (face b g) p := by
  let f (z : EAlg.Ten ℝ × Mat 4 4) := EAlg.ten (pull (EAlg.mat z.1) z.2)
  have hf : ContDiff ℝ k f :=
    EAlg.ten.contDiff.comp
      ((contDiff_snd.matrix_transpose.matrix_mul
        (EAlg.mat.contDiff.comp contDiff_fst)).matrix_mul contDiff_snd)
  have ht := contDiffAt_turn b hp
  have hj := (ht.jacmat (show ∞ + 1 ≤ ∞ by simp)).of_le hk
  have hx := ((ht.of_le hk).tendsCAt.andThen h).prodMk hj.tendsCAt
  apply (hx.andThen hf.contDiffAt.tendsCAt).congr
  · filter_upwards [tendsto_snd.eventually (isOpen_X.mem_nhds hp)] with z hz
    exact (face_apply _ _ hz).symm
  · filter_upwards [isOpen_X.mem_nhds hp] with x hx
    exact (face_apply _ _ hx).symm

theorem tendsCOn_face (hk : k ≤ ∞) (h : TendsCOn k L gg g X) (b : Bool) :
    TendsCOn k L (fun i => face b (gg i)) (face b g) X :=
  fun _ hp => tendsCAt_face hk hp (h _ (turn_mem.mpr hp))

theorem contDiffAt_face (hk : k ≤ ∞) (hp : p ∈ X)
    (h : ContDiffAt ℝ k g (turn b p)) : ContDiffAt ℝ k (face b g) p :=
  (tendsCAt_face (L := 𝓝 p) hk hp h.tendsCAt).contDiffAt

end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
