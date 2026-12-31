module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalLatitude

/-!
# Paired chambers

The reflection is constructed at the level of the true radial clocks, as a
conjugate of sign reversal (using `speed` to adjust the clock far into the
expanding side). At the same time one does a radial shift of chamber time:
on the expanding side the new chamber time is exactly minus the expanding
time. Thus on `X` one obtains a reflection of Cartesian time simultaneous
with a radial stretch. The choice of `speed` for large values ensures the
radial stretch goes away altogether near the axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open Extensions

section
namespace PRS
open Cyl _root_.Set Real
open scoped Topology _root_.ContDiff

open _root_.Filter World
namespace Mirror

/-- Adjustment to the radial clock far on the expanding side of its range. -/
def soft (w : ℝ) : ℝ := w + smoothTransition (w - 14) * (16 + w/100 - w)

def speed (w : ℝ) : ℝ :=
  soft w + smoothTransition (w - 60) * (99 * w - soft w)

/-- Reflecting relation between true radial clocks. -/
def swap (w : ℝ) : ℝ := Function.invFun speed (-speed w)

def shift (w : ℝ) : ℝ := if 0 ≤ w then w else -swap w

def stretch (w : ℝ) : ℝ := (swap w - w)/100 + shift w

@[irreducible]
def rev (x : V 4) : V 4 :=
  tx (-x 0) (exp (stretch (rI (sp (toI x)))) • sp x)

variable {w : ℝ}

private def rising (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ w, 0 < deriv f w

private theorem splice (a : ℝ) (f g : ℝ → ℝ)
    (hf : rising f) (hg : rising g) (h : ∀ w ∈ Icc a (a+1), f w ≤ g w) :
    rising (fun w => f w + smoothTransition (w - a) * (g w - f w)) := by
  let t (w) := smoothTransition (w - a)
  have ht : ContDiff ℝ ∞ t := smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨hf.1.add (ht.mul (hg.1.sub hf.1)), fun w => ?_⟩
  rcases lt_or_ge w a with ha | ha
  · refine (hf.2 w).trans_eq (EventuallyEq.deriv_eq ?_)
    filter_upwards [gt_mem_nhds ha] with z hz
    rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le), zero_mul, add_zero]
  rcases lt_or_ge (a+1) w with hb | hb
  · refine (hg.2 w).trans_eq (EventuallyEq.deriv_eq ?_)
    filter_upwards [lt_mem_nhds hb] with z hz
    rw [smoothTransition.one_of_one_le (by linarith), one_mul]; ring
  have df := (hf.1.differentiable (by simp) w).hasDerivAt
  have dg := (hg.1.differentiable (by simp) w).hasDerivAt
  have dt := (ht.differentiable (by simp) w).hasDerivAt
  refine lt_of_lt_of_eq ?_ (df.add (dt.mul (dg.sub df))).deriv.symm
  have tn : 0 ≤ t w := smoothTransition.nonneg _
  have tp : 0 ≤ 1 - t w := sub_nonneg.mpr (smoothTransition.le_one _)
  have mt : Monotone t := fun _ _ hij => smoothTransition.monotone (by gcongr)
  rw [Pi.sub_apply]
  rcases le_total (deriv f w) (deriv g w) with hfg | hgf
  · exact add_pos_of_pos_of_nonneg (hf.2 w) <| add_nonneg
      (mul_nonneg mt.deriv_nonneg (sub_nonneg.mpr (h w ⟨ha, hb⟩)))
      (mul_nonneg tn (sub_nonneg.mpr hfg))
  · linarith only [hg.2 w, mul_nonneg (mt.deriv_nonneg (x := w))
      (sub_nonneg.mpr (h w ⟨ha, hb⟩)), mul_nonneg tp (sub_nonneg.mpr hgf)]

private theorem soft_right (hw : 15 ≤ w) : soft w = 16 + w/100 := by
  rw [soft, smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem rising_speed : rising speed := by
  refine splice 60 soft (fun w => 99*w) ?_ ⟨by fun_prop, by simp⟩ ?_
  · apply splice 14 (fun w => w) (fun w => 16 + w/100)
      ⟨contDiff_id, by simp⟩ ⟨by fun_prop, ?_⟩
    · rintro w ⟨l, r⟩; linarith
    · intro w
      rw [(((hasDerivAt_id' w).div_const 100).const_add 16).deriv]
      norm_num
  · rintro w ⟨l, r⟩
    rw [soft_right (by linarith)]
    linarith

theorem speed_left (hw : w ≤ 14) : speed w = w := by
  rw [speed, smoothTransition.zero_of_nonpos (by linarith), soft,
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem speed_right (hw : 61 ≤ w) : speed w = 99*w := by
  rw [speed, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem speed_sixty : speed 60 = 16.6 := by
  rw [speed, soft_right (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

theorem speed_mono : StrictMono speed :=
  strictMono_of_deriv_pos rising_speed.2

theorem speed_surj : Function.Surjective speed := by
  intro a
  have hz : a ∈ Icc (speed (min a 14)) (speed (max a 61)) := by
    rw [speed_left (min_le_right _ _), speed_right (le_max_right _ _)]
    refine ⟨min_le_left .., (le_max_left _ 61).trans ?_⟩
    linarith only [le_max_right a 61]
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc
    ((min_le_left a 14).trans (le_max_left a 61))
    rising_speed.1.continuous.continuousOn hz
  exact ⟨w, hw⟩

theorem speed_swap (w : ℝ) : speed (swap w) = -speed w :=
  Function.invFun_eq (speed_surj _)

theorem swap_swap (w : ℝ) : swap (swap w) = w :=
  speed_mono.injective (by rw [speed_swap, speed_swap, neg_neg])

theorem swap_center (hl : -14 ≤ w) (hu : w ≤ 14) : swap w = -w :=
  speed_mono.injective (by rw [speed_swap, speed_left hu, speed_left (by linarith)])

theorem swap_anti : StrictAnti swap := by
  intro x y h
  rw [← speed_mono.lt_iff_lt, speed_swap, speed_swap]
  exact neg_lt_neg (speed_mono h)

theorem cd_swap : ContDiff ℝ ∞ swap := by
  let e := (StrictMono.orderIsoOfSurjective speed speed_mono speed_surj).toHomeomorph
  have h := e.contDiff_symm_deriv
    (fun w => (rising_speed.2 w).ne')
    (fun w => (rising_speed.1.differentiable (by simp) w).hasDerivAt) rising_speed.1
  have h' : ContDiff ℝ ∞ e.symm := h
  have he : swap = e.symm ∘ (fun w => -speed w) := by
    funext w
    apply e.injective
    rw [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact speed_swap w
  rw [he]
  exact h'.comp rising_speed.1.neg

theorem swap_zero : swap 0 = 0 := by
  rw [swap_center (by norm_num) (by norm_num), neg_zero]

theorem shift_right (h : -14 ≤ w) : shift w = w := by
  unfold shift
  split
  · rfl
  · rw [swap_center h (by linarith), neg_neg]

theorem shift_left (h : w ≤ 14) : shift w = -swap w := by
  unfold shift
  split
  · rw [swap_center (by linarith) h, neg_neg]
  · rfl

theorem shift_swap (w : ℝ) : shift (swap w) = -shift w := by
  rcases le_total 0 w with h | h
  · rw [shift_left, swap_swap, shift_right (by linarith)]
    exact (swap_anti.antitone h).trans (by rw [swap_zero]; norm_num)
  · rw [shift_left (w := w) (by linarith), neg_neg, shift_right]
    exact le_trans (by rw [swap_zero]; norm_num) (swap_anti.antitone h)

theorem stretch_swap (w : ℝ) : stretch (swap w) = -stretch w := by
  rw [stretch, stretch, shift_swap, swap_swap]; ring

theorem cd_stretch : ContDiff ℝ ∞ stretch := by
  refine (((cd_swap.sub contDiff_id).div_const _).add ?_)
  apply contDiff_iff_contDiffAt.mpr
  intro w
  rcases lt_or_ge (-14) w with h | h
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact shift_right hz.le
  · apply cd_swap.neg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show w < 14 by linarith)] with z hz
    exact shift_left hz.le

theorem stretch_right (hw : 61 ≤ w) : stretch w = 0 := by
  have e : swap w = -(99*w) :=
    speed_mono.injective (by rw [speed_swap, speed_right hw, speed_left (by linarith)])
  rw [stretch, shift_right (by linarith), e]
  ring

theorem stretch_left (hw : w ≤ swap 61) : stretch w = 0 := by
  have e : 61 ≤ swap w := by simpa only [swap_swap] using swap_anti.antitone hw
  rw [← swap_swap w, stretch_swap, stretch_right e, neg_zero]

private theorem blend_symm (w : ℝ) : blend (-w) = 1 - blend w := by
  rw [blend, blend, smoothTransition, smoothTransition,
    show -w + 1/2 = 1-(w + 1/2) by ring, sub_sub_cancel,
    add_comm (expNegInvGlue (1-_)) (expNegInvGlue _)]
  have h := smoothTransition.pos_denom (w + 1/2)
  rw [eq_sub_iff_add_eq, ← add_div, add_comm (expNegInvGlue (1-_)) _, div_self h.ne']

theorem qI_right (h : 1/2 ≤ w) : qI w = exp w := by
  rw [qI_eq, qD_right h, mul_one]

private theorem q_swap_aux (hw : 0 ≤ w) :
    exp (shift w) * qI (swap w) = -qI w := by
  rw [shift_right (by linarith)]
  rcases le_total w (1/2) with h | h
  · rw [swap_center (by linarith) (by linarith), qI, qI, blend_symm, exp_neg]
    field_simp
    ring
  · have hh := swap_anti.antitone h
    rw [swap_center (w := 1/2) (by norm_num) (by norm_num)] at hh
    rw [qI_right h, qI_left (by linarith)]
    ring

theorem q_swap (w : ℝ) : exp (shift w) * qI (swap w) = -qI w := by
  rcases le_total 0 w with h | h
  · exact q_swap_aux h
  have e := q_swap_aux (show 0 ≤ swap w by simpa [swap_zero] using swap_anti.antitone h)
  rw [swap_swap, shift_swap] at e
  rw [← neg_neg (qI (swap w)), ← e, mul_neg, ← mul_assoc, ← exp_add]
  simp

def flip (x : V 3) := exp ((swap (rI x) - rI x)/100) • x

variable {x : V 3}

@[simp] theorem flip_zero : flip x = 0 ↔ x = 0 := by simp [flip]

theorem rI_flip (hx : x ≠ 0) : rI (flip x) = swap (rI x) := by
  rw [flip, rI_exp_smul hx]; ring

theorem flip_flip (x : V 3) : flip (flip x) = x := by
  by_cases hx : x = 0
  · rw [flip_zero.mpr (flip_zero.mpr hx), hx]
  · rw [flip, rI_flip hx, swap_swap, flip, smul_smul, ← exp_add]
    rw [show (rI x - swap (rI x))/100 + _ = 0 from ?_, exp_zero, one_smul]
    ring

theorem rev_ofI_tx (τ : ℝ) (hx : x ≠ 0) :
    rev (ofI (tx τ x)) = ofI (tx (τ - shift (rI x)) (flip x)) := by
  rw [rev, toI_ofI, sp_tx, ofI_tx _ hx, ofI_tx _ (flip_zero.not.mpr hx),
    sp_smul, sp_tx, Pi.smul_apply, tx_zero, rI_flip hx]
  rw [← tx_smul]
  congr 1
  · rw [show -(τ - _) = -τ + shift (rI x) by ring, exp_add, mul_assoc, q_swap, mul_neg]
    rfl
  · rw [flip, stretch, smul_smul, smul_smul, ← exp_add, ← exp_add]
    ring_nf

theorem split_off {p : V 4} (hp : sp p ≠ 0) :
    ∃ τ x, x ≠ 0 ∧ ofI (tx τ x) = p := by
  have e := ofI_toI (Or.inl hp)
  rw [← e] at hp ⊢
  rw [sp_ofI] at hp
  exact ⟨_, _, right_ne_zero_of_smul hp, congrArg ofI (tx_sp _)⟩

theorem time_rev (p : V 4) : rev p 0 = -p 0 := by rw [rev, tx_zero]

theorem space_rev_zero (p : V 4) : sp (rev p) = 0 ↔ sp p = 0 := by simp [rev]

theorem rev_rev (p : V 4) : rev (rev p) = p := by
  by_cases hp : sp p = 0
  · rw [rev, time_rev, neg_neg, (space_rev_zero _).mpr hp, smul_zero, ← hp, tx_sp]
  · obtain ⟨τ, x, hx, rfl⟩ := split_off hp
    rw [rev_ofI_tx _ hx, rev_ofI_tx _ (flip_zero.not.mpr hx), rI_flip hx,
        shift_swap, sub_neg_eq_add, sub_add_cancel, flip_flip]

theorem rev_smul (a : ℝ) (p : V 4) :
    rev (exp a • p) = exp a • rev p := by
  rw [rev, rev, ← tx_smul, sp_smul, Pi.smul_apply, smul_eq_mul, mul_neg]
  congr 1
  by_cases hp : sp p = 0
  · simp [hp]
  · rw [toI_exp_smul (Or.inl hp), sp_tx, smul_comm]

def timeFlip (p : V 4) := tx (-p 0) (sp p)

theorem rev_left (τ : ℝ) (hx : rad x ≤ radiusAt (swap 61)) :
    rev (ofI (tx τ x)) = timeFlip (ofI (tx τ x)) := by
  rw [timeFlip, rev, toI_ofI, sp_tx]
  by_cases hx0 : x = 0
  · rw [sp_ofI, sp_tx, hx0, smul_zero, smul_zero]
  · rw [stretch_left ((rI_le_iff hx0).mpr hx), exp_zero, one_smul]

theorem rev_right (τ : ℝ) (hx : rad x ≤ radiusAt (-99 * 61)) :
    rev (ofD (tx τ x)) = timeFlip (ofD (tx τ x)) := by
  rw [timeFlip, rev]
  by_cases hx0 : x = 0
  · rw [sp_ofD, sp_tx, hx0, smul_zero, smul_zero]
  · rw [ofD_eq_ofI _ hx0, toI_ofI, sp_tx, rI_ofDisk hx0,
        stretch_right ((le_rD_iff hx0).mpr hx), exp_zero, one_smul]

variable {p : V 4}

theorem rev_axis (hp : p ∈ X) (he : sp p = 0) : rev =ᶠ[𝓝 p] timeFlip := by
  rcases dom_cover hp with hp | hp
  · rw [← ofI_toI hp, sp_ofI] at he
    have he' : rad (sp (toI p)) = 0 := by simpa using he
    have h : ∀ᶠ q in 𝓝 p, rad (sp (toI q)) < radiusAt (swap 61) :=
      ((continuous_rad.comp continuous_sp).continuousAt.comp
        (contDiffAt_toI hp).continuousAt).eventually_lt continuousAt_const
        (he'.trans_lt (radiusAt_pos _))
    filter_upwards [h, isOpen_domI.mem_nhds hp] with q hq hqd
    rw [← ofI_toI hqd, ← tx_sp (toI q)]
    exact rev_left _ hq.le
  · rw [← ofD_toD hp, sp_ofD] at he
    have he' : rad (sp (toD p)) = 0 := by simpa using he
    have h : ∀ᶠ q in 𝓝 p, rad (sp (toD q)) < radiusAt (-99 * 61) :=
      ((continuous_rad.comp continuous_sp).continuousAt.comp
        (contDiffAt_toD hp).continuousAt).eventually_lt continuousAt_const
        (he'.trans_lt (radiusAt_pos _))
    filter_upwards [h, isOpen_domD.mem_nhds hp] with q hq hqd
    rw [← ofD_toD hqd, ← tx_sp (toD q)]
    exact rev_right _ hq.le

theorem cd_rev (hp : p ∈ X) : ContDiffAt ℝ ∞ rev p := by
  have ht : ContDiffAt ℝ ∞ (fun q => -q 0) p :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.neg
  by_cases he : sp p = 0
  · exact (ht.tx contDiff_sp.contDiffAt).congr_of_eventuallyEq (rev_axis hp he)
  · have hs : p ∈ domI := Or.inl he
    rw [← ofI_toI hs, sp_ofI] at he
    unfold rev
    have hx : ContDiffAt ℝ ∞ (fun q => sp (toI q)) p :=
      contDiff_sp.contDiffAt.comp p (contDiffAt_toI hs)
    have hr : ContDiffAt ℝ ∞ (fun q => rI (sp (toI q))) p :=
      (contDiffAt_rI (right_ne_zero_of_smul he)).comp (f := fun q => sp (toI q)) p hx
    have ht' : ContDiffAt ℝ ∞ (fun q => stretch (rI (sp (toI q)))) p :=
      cd_stretch.contDiffAt.comp p hr
    exact ht.tx (ht'.exp.smul contDiff_sp.contDiffAt)

end Mirror

end PRS
end

namespace Cyl
open PRS.Mirror Real
open scoped _root_.ContDiff

/-- Full expanding chart: use the shrinking chart after mirror reversal,
negating chamber time to evolve towards expansion. Equivalently, this will
be `PRS.into true` after `timeFlip`. -/
def ofBall := PRS.Mirror.rev ∘ ofI ∘ timeFlip
def toBall := timeFlip ∘ toI ∘ PRS.Mirror.rev

theorem rev_mem_domI (p : V 4) : PRS.Mirror.rev p ∈ domI ↔ p ∈ domD := by
  simp [domI, domD, space_rev_zero, time_rev]

private theorem timeFlip_timeFlip (p : V 4) : timeFlip (timeFlip p) = p := by simp [timeFlip]

theorem ofBall_mem (u : V 4) : ofBall u ∈ domD := by
  rw [← rev_mem_domI, ofBall, Function.comp_apply, rev_rev]
  exact ofI_mem _

theorem toBall_ofBall (u : V 4) : toBall (ofBall u) = u := by
  simp [ofBall, toBall, rev_rev, timeFlip_timeFlip]

theorem ofBall_toBall {p : V 4} (h : p ∈ domD) : ofBall (toBall p) = p := by
  simp [ofBall, toBall, timeFlip_timeFlip, ofI_toI ((rev_mem_domI p).mpr h), rev_rev]

private theorem cd_timeFlip : ContDiff ℝ ∞ timeFlip :=
  (contDiff_apply ℝ ℝ 0).neg.tx contDiff_sp

theorem contDiff_ofBall : ContDiff ℝ ∞ ofBall :=
  contDiff_iff_contDiffAt.mpr fun u =>
    (cd_rev (ofI_ne _)).comp (f := ofI ∘ timeFlip) u (contDiff_ofI.comp cd_timeFlip).contDiffAt

theorem contDiffAt_toBall {p : V 4} (h : p ∈ domD) : ContDiffAt ℝ ∞ toBall p :=
  cd_timeFlip.contDiffAt.comp p ((contDiffAt_toI ((rev_mem_domI _).mpr h)).comp p
    (cd_rev (domD_subset_X h)))

theorem ofBall_shift (t a : ℝ) (x : V 3) :
    ofBall (tx (t + a) x) = exp a • ofBall (tx t x) := by
  simp only [ofBall, Function.comp_apply, timeFlip, tx_zero, sp_tx]
  rw [show -(t+a) = -t-a by ring, ofI_shift, rev_smul]

end Cyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
