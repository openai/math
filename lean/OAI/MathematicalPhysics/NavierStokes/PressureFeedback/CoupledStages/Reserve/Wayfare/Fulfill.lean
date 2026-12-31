module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Wayfare.RedeemingEReserveSales
import OAI.Analysis.AsymptoticField.MovingDomain.ArcVariation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.CoupledStages.Reserve.Wayfare

open PressureFeedback PolarPhase Journey Pulse Analysis.AsymptoticField MovingDomain Set Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open Material (Farm)
open BufferedCylinder (Day Hall Appointment Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

open NonlinearStack StressInverse
open JoinedLayer (Page)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Days)
open HarmonicTransfer (FarApart)
open BufferedCylinder (Dates PaidOK)
open Recipe

attribute [local instance] Recipe.plan

section
variable [Scale] [p : Params] {x : AsymptoticVector3} {t w : 𝓡}
variable {d : ProbeBudget} {S : Stress} {v : Weights}

/-! ## Opening the reserve

A real-time (value, not jet) approximation over a roomy page implies Fare approximation on
the desk width, when approximating any path filed over that page. Applies
directly to excursion bias. We'll also use it with a frozen ordinary
command.
-/

section
wvariable Recipe
variable [Planned]

abbrev room := brief.band false

lemma together (hx : x ∈ Journey.W) (ht : t ∈ suffix) : full.F x t = brief.F x t :=
  (Planned.sync x hx).eq ht

lemma together_circle (hx : x ∈ Journey.W) (ht : t ∈ suffix) :
    full.circle x t = brief.circle x t := by
  simp only [Journey.circle, Journey.D, axis, together hx ht]

wvariable JoinedLayer.Page FarApart ReferenceMotion.Days
  GridOK Cadence.Calendar BufferedCylinder.Dates
wvariable ClockAgreement.ShortGates YardLaws

/-- On a synchronized page, to match f, buy response to v
approximating g (untapered) in value. Wide filing -> tight fare. -/
lemma capture (hd : Stationed d) (hx : x ∈ Journey.W) (ht : t ∈ suffix)
    (hw : w ∈ d.clock.width t) (wide : WideFiled (response false v))
    {f : Pulse.Path} {g : Stress} (hf : MovingDomain.HasLineExtensionBound (room.page t) f)
    (fit : Fits scene grid slowRaw v g)
    (close : ∀ s ∈ (room.page t).dom,
      ‖(shade x * gardenA x) ^ 2 • g (s, x) - f s‖ ≤ changeDue) :
    Fare (fun z => deviator (response false v x (t + z * w) - f (t + z * w))) changeDue := by
  have resp : MovingDomain.HasLineExtensionBound room (response false v x) := (wide x hx).filed
  apply ((Loan.deviator ((resp.page t).loan.sub hf.loan)).filed.fare_narrow
    (Planned.short_ok.band false) (suffix_screen le_rfl ht) _ (hd.small ht.1 hw))
  intro s hs
  rw [Function.comp_apply]
  rw [slow_response v x s,
    ← sub_add_sub_cancel _ ((shade x * gardenA x) ^ 2 • g (s, x)), deviator_add]
  refine um_add ?_ ((norm_deviator_le _).trans (close s hs))
  rw [← smul_sub, deviator_smul, norm_smul]
  have p : ‖shade x‖ ≤ 1 := shade_price.bound hx
  obtain ⟨c, hc⟩ := fit x hx s hs.1
  have h := (norm_deviator_le _).trans hc
  rw [deviator_sub, deviator_smul, deviator_one, smul_zero, sub_zero] at h
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.trans ?_)
  · trop [p, norm_garden x]
  · unfold changeDue; tfast

end

section
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (gesture)

wvariable Material.Farm

lemma circle_fare {j : Journey} (hj : j.OK)
    (hx : x ∈ Journey.W) (ht : t ∈ j.U) (hw : w ∈ j.width false t) :
    Fare (fun z => j.circle x (t + z * w)) (pr 300 / j.depth t) := by
  refine (hj.base ⟨x, t, 0, w⟩ ⟨hx, ht, .inr ⟨rfl, hw⟩⟩).circle.congr ?_
  intro z _
  simp only [Line.X, Line.T, smul_zero, add_zero]

section
wvariable ClockAgreement.ShortGates Plate.OnScreen YardLaws Recipe
variable [Planned]

lemma circle_lineExtensionBound (hx : x ∈ Journey.W) :
    MovingDomain.LineExtensionBound room (brief.circle x) (pr 300) := by
  refine LineExtensionBound.of_clock
    (Planned.short_ok.band false) (Real.exp_pos _).le ?_ ?_
  · exact circle_ni entry_le _ hx
  · exact fun _ ht _ hw => (circle_fare Planned.short_ok hx ht hw).mono
      (div_le_self (Real.exp_pos _).le (Planned.short_ok.high _ ht))

/-- Correction for the dip of the circle coefficient below the foundation. -/
def dip (x : AsymptoticVector3) (t : 𝓡) :=
  (ReferenceMotion.gesture t * gardenA x ^ 2) • brief.circle x t

wvariable FarApart Plate.Work

lemma dip_hasLineExtensionBound (hx : x ∈ Journey.W) :
    MovingDomain.HasLineExtensionBound room (Wayfare.dip x) := by
  have g : MovingDomain.LineExtensionBound room ReferenceMotion.gesture 1 :=
    .of_clock (Planned.short_ok.band false) zero_le_one
      (Plate.Work.reg.ni.mono (subset_univ _))
      (fun _ ht _ hw => gesture_fare _ (le_trans (le_of_lt hw)
        ((span_small ht.1).trans (by tfast))))
  exact ((g.mul (.const _ _)).smul (circle_lineExtensionBound hx)).filed

-- The tapered order misses only where the garden weight is already tiny.
lemma close_dip (hx : x ∈ Journey.W) (ht : t ∈ brief.U) :
    ‖(shade x * gardenA x) ^ 2 • fundCharge.target scene (t, x) - Wayfare.dip x t‖ ≤ changeDue := by
  have e : fundCharge.target scene (t, x) =
      (ReferenceMotion.gesture t * shade x) • brief.circle x t := by
    rw [Charge.target, Journey.circle]
    exact mul_smul ..
  rw [e, dip, smul_smul]
  by_cases h : shade x = 1
  · rw [h, one_mul, mul_one, mul_comm _ (ReferenceMotion.gesture t), sub_self, norm_zero]
    exact change_nonneg
  · rw [← sub_smul, norm_smul]
    have b : ‖(shade x * gardenA x) ^ 2 * (ReferenceMotion.gesture t * shade x) -
      ReferenceMotion.gesture t * gardenA x ^ 2‖ ≤
        ((pr 314)⁻¹) ^ 2 := by
      apply um_sub <;> trop [shade_lost h, norm_gesture t, shade_price.bound hx]
    unfold changeDue
    trop [b, (circle_lineExtensionBound hx).bound ht]

end

section
wvariable GridOK Plate.CurrentLaws BufferedCylinder.Appointment Return.Baseline

lemma bill_circle (hd : Stationed d) (h : d.World) : Bill d d.circleS where
  filed := by obtain ⟨_, _, _, _, a⟩ := h.circle hd.tier; exact a.hasLineExtensionBound_stress
  inside := by
    rw [hd.D, hd.circle]
    exact ((Plate.CurrentLaws.screen GridOK.n.lt.le
      (by norm_num) (by norm_num)).inside.weaken
      ((prod_mono_right (yard_mono (by norm_num))).trans hd.K))

end

open Tension
wvariable Plate.Work SetUp

/-- Synchronization of foundation plus pulse bias with the
prescribed circle (ignoring pressure). -/
lemma triangle (hd : Stationed d) (x : AsymptoticVector3) (t) :
    deviator (claim d (t, x)) =
      deviator (((fund + ReferenceMotion.gesture t) * gardenA x ^ 2) • full.circle x t) := by
  have k : fund + ReferenceMotion.gesture t = fund * Page.gamma t := by
    rw [Plate.Work.gamma t, SetUp.frac,
      mul_add, mul_one, mul_inv_cancel_left₀ (cpowN_pos _).ne']
  rw [k, claim, Pi.smul_apply, hd.circle, ReferenceMotion.Playhead.circle, Journey.circle]
  change deviator (fund • (-(Page.gamma t * gardenA x ^ 2 * full.D x t)) • _) =
    deviator (_ • full.D x t • Stroke.projector ((Plate.play nodeN).string (t, x)))
  rw [project, smul_smul, smul_smul, mul_assoc fund, mul_assoc fund, mul_neg,
    deviator_smul, deviator_smul, deviator_sub, deviator_one, zero_sub, smul_neg, neg_smul]

wvariable FarApart GridOK Cadence.Calendar BufferedCylinder.Dates
  ClockAgreement.ShortGates YardLaws Recipe
variable [Planned]

lemma discount [Depth₁] (hd : Stationed d) : Discount d (claim d) := by
  intro x hx t ht he w hw
  have small := hd.small ht.1 hw
  have gesture := gesture_fare t (small.le.trans ((span_small ht.1).trans (by tfast)))
  have one : 1 ≤ ‖fund‖ := by rw [norm_cpowN]; tfast
  have g := (LineExtensionBound.const _ fund).add_same (gesture.mono one)
  have c := circle_fare Planned.long_ok hx ht small
  refine (Loan.deviator (((g.mul (.const _ (gardenA x ^ 2))).smul c).mono ?_)).congr
    (fun z _ => triangle hd _ _)
  change _ * (pr 300 / d₁ nodeN t) ≤ (pr 311.9)⁻¹
  rw [norm_cpowN]
  trop [sync_deep n_le he, norm_garden x]

wvariable ReferenceMotion.Days Plate.OnScreen

-- In common time: claim = foundation + dip, modulo isotropic.
lemma bias_match (hd : Stationed d) (wide : WideFiled (response false key)) :
    Matches d (claim d) (foundation + response false key) := by
  intro x hx t ht w hw
  refine (capture hd hx ht hw wide ((Wayfare.dip_hasLineExtensionBound hx).page t) slowPlan.fits
    (fun s hs => Wayfare.close_dip hx hs.1)).congr ?_
  intro z hz
  have hs := suffix_stable ht (hd.step ht.1 hw hz)
  simp only [Pi.add_apply]
  rw [deviator_sub, triangle hd, together_circle hx hs,
    add_mul, add_smul, deviator_add, deviator_add, foundation, deviator_sub, dip]
  exact add_sub_add_left_eq_sub ..

open Slot (tau)

wvariable Plate.CurrentLaws Depth₁ Shape Hosted Motor.Canteen Circle Isle.Theory
variable [Sold]

lemma bias {s} (hd : Stationed (desk s)) :
    (desk s).Rough (deviator ∘ (gross - Slot.tau • (desk s).circleS)) Slot.tau Stage.ghost.radius :=
  startup hd ((bill_circle hd (Hosted.desk_world s)).smul _) (discount hd)
    (bias_match hd Sold.bias_extra)

end

/-! ## Ordinary orders

Desk-issued slow commands extend onto our short itinerary:
we can harmlessly clamp their time below by their activation time
(using their dormancy for some time after that).
On a roomy page their values are nearly constant, and they have
small Fare variation at any width the desk uses, both by
billing of their time derivative. This and the wide filing of
sold slow responses suffice to match on actual days.
-/

namespace RoundTrip

variable {s : 𝓡}
wvariable BufferedCylinder.Day BufferedCylinder.Hall BufferedCylinder.Appointment
  ReferenceMotion.Plate Material.Farm JoinedLayer.Page

def clamp (t : 𝓡) := max activate t
/-- Clamp a slow command by activation, so it's filed in
active coordinates throughout the short journey. -/
def Z (S : Stress) (q : ST) := S (clamp q.1, q.2)

variable (hd : Stationed d)
include hd

lemma mem (ht : t ∈ full.U) (hx : x ∈ Journey.W) : (t, x) ∈ d.D := hd.D.ge ⟨ht, hx⟩

lemma bill (h : d.Slow S) : Bill d S :=
  ⟨h.loan.filed, (hd.roof h.inside).weaken inter_subset_left⟩

variable [FarApart]

lemma late (h : t ∈ d.late) : activate < t := by
  rw [← hd.act]
  exact not_le.mp (fun he => ProbeBudget.Climate.before_act he h)

lemma unclamp (h : t ∈ d.late) : clamp t = t := max_eq_right (late hd h).le

omit [BufferedCylinder.Appointment] [Material.Farm] [JoinedLayer.Page] hd in
lemma stable (ht : t ∈ brief.U) (hs : ‖s - t‖ ≤ span t) : s ∈ d.late ↔ t ∈ d.late := by
  have h := hs.trans_lt ((span_small ht.1).trans_lt (show _ < StressInverse.margin by tfast))
  rw [ProbeBudget.late, mem_after, mem_after]
  exact ⟨fun g => g.trans (.ball h), fun g => g.trans (.ball' h)⟩

wvariable GridOK BufferedCylinder.Dates BufferedCylinder.PaidOK

lemma quiet (h : d.Slow S) : Quiet S :=
  fun _ hx _ ht he => h.inside.eq_zero (RoundTrip.mem hd ht hx)
    fun ha => (late hd ha.1).not_ge (he.trans pier_act.1.le)

wvariable ReferenceMotion.Days ClockAgreement.ShortGates

lemma here (ht : t ∈ brief.U) (hx : x ∈ Journey.W) : (clamp t, x) ∈ d.paid.dom := by
  have hs : clamp t ∈ suffix := by
    rcases le_total t activate with h | h
    · rw [clamp, max_eq_left h]; exact act_suffix
    · rw [clamp, max_eq_right h]
      exact reaches_suffix ht.1 (sync_act.1.le.trans h)
  exact ⟨RoundTrip.mem hd (suffix_screen n_le hs) hx, .inl
    (hd.act.le.trans (le_max_left ..)), trivial⟩

lemma active (ht : t ∈ brief.U) (hx : x ∈ Journey.W) (hl : t ∈ d.late) :
    (t, x) ∈ d.paid.dom := by
  simpa only [unclamp hd hl] using RoundTrip.here hd ht hx

def slope (d : ProbeBudget) (S : Stress) (x : AsymptoticVector3) :=
  d.late.indicator (fun t => MovingDomain.dot S (t, x))

variable (h : d.Slow S)
include h

lemma ni : NearlyInternalOn (Z S) (brief.U ×ˢ Journey.W) :=
  h.paid.ni.comp
    (((NearlyInternalOn.const _).max NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ hp => here hd hp.1 hp.2)

lemma ni_time (hx : x ∈ Journey.W) : NearlyInternalOn (fun t => Z S (t, x)) brief.U :=
  (ni hd h).comp (NearlyInternalOn.id.prod (.const _)) (fun _ ht => ⟨ht, hx⟩)

lemma size (ht : t ∈ brief.U) (hx : x ∈ Journey.W) : ‖Z S (t, x)‖ ≤ cost 311 := by
  have hs := h.paid.bound (here hd ht hx)
  rw [hd.tier] at hs; exact hs

-- Charge slits at desk width (when active); otherwise, zero
-- regardless of width within this page.
lemma slope_fare (ht : t ∈ brief.U) (hx : x ∈ Journey.W) (hw : ‖w‖ ≤ span t)
    (hm : t ∈ d.paid.clock.dom → w ∈ d.clock.width t) :
    Fare (fun z => slope d S x (t + z * w)) (cost 316.5) := by
  by_cases hl : t ∈ d.late
  · have hp := active hd ht hx hl
    have f := h.dot.time_fare hd.layout.paidOK hp (hm (hd.layout.paidOK.time hp))
    rw [hd.tier] at f
    refine (f.mono (show cost 316 * cost 311 ≤ cost 316.5 by tfast)).congr ?_
    exact fun _ hz => indicator_of_mem ((stable (d := d) ht (room_step hw hz)).mpr hl) _
  · refine ((LineExtensionBound.zero _).mono (Real.exp_pos _).le).congr ?_
    exact fun _ hz => indicator_of_notMem (mt (stable (d := d) ht (room_step hw hz)).mp hl) _

lemma slope_price (ht : t ∈ brief.U) (hx : x ∈ Journey.W) :
    ‖slope d S x t‖ ≤ cost 316.5 := by
  have hw : ‖(0 : 𝓡)‖ ≤ span t := norm_zero.le.trans (minimum_pos.le.trans (minimum_span t))
  simpa using (slope_fare hd h ht hx hw hd.layout.paidOK.clock.zero).bound MovingDomain.zero_mem_slit

variable [YardLaws]

lemma support (ht : t ∈ brief.U) (hx : x ∈ Journey.W) (he : Z S (t, x) ≠ 0) :
    gardenA x = 1 ∧ t ∈ d.late := by
  have ⟨hl, hb⟩ := h.inside (here hd ht hx).1 he
  change clamp t ∈ _ at hl
  refine ⟨garden_core (by norm_num) (hd.body.le hb), ?_⟩
  rwa [clamp, max_eq_right ((lt_max_iff.mp (late hd hl)).resolve_left (lt_irrefl _)).le] at hl

lemma restore (ht : t ∈ suffix) (hx : x ∈ Journey.W) : Z S (t, x) = S (t, x) := by
  by_cases hl : t ∈ d.late
  · exact congrArg (fun s => S (s, x)) (unclamp hd hl)
  · rw [h.inside.eq_zero (mem hd (suffix_screen n_le ht) hx) fun he => hl he.1]
    exact not_not.mp (fun he => hl (support hd h (suffix_screen le_rfl ht) hx he).2)

lemma deriv (ht : t ∈ brief.U) (hx : x ∈ Journey.W) :
    HasDerivAt (fun s => Z S (s, x)) (slope d S x t) t := by
  have hr := Metric.closedBall_mem_nhds t (minimum_pos.trans_le (minimum_span t))
  by_cases hl : t ∈ d.late
  · rw [slope, indicator_of_mem hl]
    apply (h.paid.filed.hasDerivAt hd.layout.paidOK (active hd ht hx hl)).congr_of_eventuallyEq
    filter_upwards [hr] with s hs
    exact congrArg (fun u => S (u, x)) (unclamp hd ((stable (d := d) ht
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hs)).mpr hl))
  · rw [slope, indicator_of_notMem hl]
    apply (hasDerivAt_const _ (0 : AsymptoticMatrix3)).congr_of_eventuallyEq
    filter_upwards [hr] with s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    exact not_not.mp fun he => hl ((stable (d := d) ht hs).mp
      (support hd h (screen_move entry_le ht hs) hx he).2)

-- Desk-width slits: command moves at small price.
lemma vary (ht : t ∈ brief.U) (hx : x ∈ Journey.W) (hw : ‖w‖ ≤ span t)
    (hm : t ∈ d.paid.clock.dom → w ∈ d.clock.width t) :
    Fare (fun z => Z S (t + z * w, x) - Z S (t, x)) changeDue := by
  refine ((slope_fare hd h ht hx hw hm).fare_prim_gap (ni_time hd h hx)
    (fun _ hs => deriv hd h hs hx)
    (fun _ hz => screen_move entry_le ht (room_step hw hz))).mono ?_
  unfold changeDue; trop [hw.trans (span_small ht.1)]

-- Throughout the roomy page: barely moves in value.
lemma close (ht : t ∈ brief.U) (hx : x ∈ Journey.W) (hs : s ∈ (room.page t).dom) :
    ‖(shade x * gardenA x) ^ 2 • Z S (s, x) - Z S (t, x)‖ ≤ changeDue := by
  have e : (shade x * gardenA x) ^ 2 • Z S (s, x) = Z S (s, x) := by
    by_cases he : Z S (s, x) = 0
    · simp [he]
    · have g := (support hd h hs.1 hx he).1
      simp [g, shade_one g]
  rw [e]
  have a := (LaunchDepth.Track.ord_screen t1 _).uIcc_subset ht hs.1
  refine ((ni_time hd h hx).mono a |>.norm_sub_le'
    (fun _ hu => (deriv hd h (a hu) hx).hasDerivWithinAt)
    (fun _ hu => slope_price hd h (a hu) hx)).trans ?_
  have b : ‖s - t‖ ≤ span t := hs.2
  unfold changeDue
  trop [b.trans (span_small ht.1)]

lemma thin : scene.run.Thin tips (Z S) := by
  obtain ⟨δ, hδ, small⟩ := hd.layout.paidOK.clock.lower
  have pos := lt_min minimum_pos hδ
  refine ⟨_, pos, cost 311, LineExtensionBound.mk' (Real.exp_pos _).le (ni hd h) ?_⟩
  rintro ⟨t, x⟩ ⟨w, v⟩ ray
  have ht := ray.mem.1
  have hx := ray.mem.2
  rcases split_ray ray pos with ⟨hw, rfl⟩ | ⟨rfl, hv⟩
  · have price := vary hd h ht hx (le_trans (lt_min_iff.mp hw).1.le (minimum_span t))
      (fun h' => hd.layout.paidOK.clock.small h' ((lt_min_iff.mp hw).2.trans_le (small t h')))
    refine ((price.mono (show changeDue ≤ cost 311 by unfold changeDue; tfast)).add_same
      ((LineExtensionBound.const _ _).mono (size hd h ht hx))).congr ?_
    intro z _
    simp
  · have cap : ‖d.paid.cap (clamp t) v‖ < 1 := by
      apply (cap_lt d.tier.H_pos d.tier.H_payZ).mpr
      rw [hd.tier]; exact hv
    have f := h.paid.space_fare hd.layout.paidOK (here hd ht hx) cap
    rw [hd.tier] at f
    refine f.congr (fun z _ => ?_)
    simp [Z]

lemma ordinary : Ordinary scene fundCharge (Z S) (cost 311) where
  price := ⟨by tfast, le_rfl⟩
  filed := thin hd h
  size _ hx _ ht := size hd h ht hx
  deriv _ hx _ ht := by
    rw [dirDerivWithin_univ, ← _root_.deriv, (deriv hd h ht hx).deriv]
    exact slope_price hd h ht hx
  symm _ hx _ ht := h.symm _ (here hd ht hx).1
  support _ hx _ ht he :=
    let hs := support hd h ht hx he
    ⟨shade_one hs.1, late hd hs.2⟩

wvariable Cadence.Calendar Recipe
variable [Planned]

-- Capture with f the frozen command.
lemma exact_change {v} (wide : WideFiled (response false v))
    (fit : Fits scene grid slowRaw v (Z S)) : Matches d S (response false v) := by
  intro x hx t ht w hw
  have hu := suffix_screen le_rfl ht
  have a := capture hd hx ht hw wide (LineExtensionBound.const _ _).filed fit
    (fun _ hs => close hd h hu hx hs)
  have b := vary hd h hu hx (hd.small ht.1 hw).le (fun _ => hw)
  refine (a.sub_same (Loan.deviator b)).congr ?_
  intro z hz
  simp only [Function.comp_apply]
  rw [← deviator_sub, sub_sub_sub_cancel_right, restore hd h
    (suffix_stable ht (hd.step ht.1 hw hz)) hx]

omit hd h
wvariable Depth₁ Shape Hosted Motor.Canteen Circle Isle.Theory Law
variable [Sold]

lemma slow {a} (hd : Stationed (desk a)) (h : (desk a).Slow S) : Rebate a S := by
  obtain ⟨v, hv⟩ := slowPlan.issue _ _ (ordinary hd h)
  have pay := slow_allows le_rfl hv
  exact ticket hd (bill hd h) (quiet hd h) pay (exact_change hd h (Sold.extra pay) hv.fits)

end RoundTrip

/-! ## Beacon orders

With armored masks supplied by the station setup, each fast
order on a single note is a valid packet; we match this by a
sale for which we have direct critical-width pulse estimates.
Add up the separate settlements to pay for a wave broadcast.
-/

namespace Waves
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment (Armor thick)
open PortEnvironment.Watch

variable {f : 𝓡 → 𝓡} {m : Stress}
abbrev cash (m : Stress) (f : 𝓡 → 𝓡) (q : ST) := f q.1 • m q
variable [FarApart]

lemma tall : ‖Tier.E.tall‖ ∈ Icc (cost 313)⁻¹ (cost 311.99)⁻¹ := by
  constructor <;> rw [show Tier.E.tall = cpowN (-p.B 312) from rfl, norm_cpowN] <;> tfast

section
wvariable Recipe

lemma thick_sub : (cue.tower scene.run).Sub (PortEnvironment.thick .E) where
  dom := subset_univ _
  dir _ := by
    rintro v (⟨hv, ht⟩ | ⟨ht, hv⟩)
    · exact ⟨ht.le.trans (show _ ≤ (cost 307)⁻¹ by tfast), by
        rw [hv, (cap_linear ..).map_zero, norm_zero]
        exact zero_le_one⟩
    · refine ⟨by rw [ht, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le, ?_⟩
      exact (cap_le (Real.exp_pos _) le_rfl).mpr
        ⟨hv.1.le.trans (show _ ≤ (cost 307)⁻¹ by tfast),
         hv.2.le.trans (show _ ≤ (cost 307)⁻¹ by tfast)⟩

end

wvariable GridOK Cadence.Calendar BufferedCylinder.Dates

abbrev sharp := tight.beacon⁻¹
abbrev SignalWave (f) := Orr.Crest sharp Tier.E.tall low (high tight) f (cost 309)

lemma off (hf : SignalWave f) (ht : t ∉ scan) : f t = 0 := by
  obtain ⟨l, _, u, _⟩ := signal_gaps tight_ok
  exact hf.support _ fun he => ht (watch_scan ⟨l.le.trans he.1, he.2.trans u.le⟩)

wvariable ReferenceMotion.Plate Material.Farm

lemma quiet (hf : SignalWave f) : Quiet (cash m f) := by
  intro x _ t _ he
  have ht := he.trans_lt (gate_low GridOK.e.lt.le)
  have z := off hf (fun h => ht.not_ge (scan_slot h).1.le)
  exact (congrArg (· • m (t, x)) z).trans (zero_smul ..)

wvariable BufferedCylinder.Appointment JoinedLayer.Page

lemma stable (hd : Stationed d) (ht : t ∈ Ports.hours) (hw : w ∈ d.clock.width t)
    {z} (hz : z ∈ MovingDomain.slit) : t + z * w ∈ scan ↔ t ∈ scan := by
  have h := (hd.step ht hw hz).trans_lt
    ((span_small ht).trans_lt (show _ < PortEnvironment.Watch.margin by tfast))
  exact ⟨fun e => scan_near e (by rwa [norm_sub_rev]), fun e => scan_near e h⟩

lemma narrow (hd : Stationed d) (e : t ∈ scan) (hw : w ∈ d.clock.width t) :
    |w| ≤ sharp :=
  tight_ok.slim (scan_exposed e).1 (scan_slot e).1.le (hd.widths t hw)

lemma clock (hd : Stationed d) (hf : SignalWave f) :
    MovingDomain.LineExtensionBound d.clock f (cost 309) := by
  refine .of_clock hd.ok.clock (Real.exp_pos _).le (hf.fee.ni.mono (subset_univ _))
    (fun t ht w hw => ?_)
  by_cases e : t ∈ scan
  · exact hf.fee.fare ⟨.inl (narrow hd e hw), fun _ _ => trivial⟩
  · exact ((LineExtensionBound.zero _).mono (Real.exp_pos _).le).congr
      fun _ hz => off hf (mt (stable hd (hd.U.le ht).1 hw hz).mp e)

lemma present (hd : Stationed d) {i} (hm : d.Mask m i) (hf : SignalWave f) :
    Bill d (cash m f) :=
  ⟨(((clock hd hf).from_clock hd.ok).smul hm.loan).filed, hm.inside.smul _⟩

wvariable ClockAgreement.ShortGates Recipe
variable [Planned]

-- A signal sent on an armored channel is a packet. Uses scan
-- inside common suffix (to check planarity for brief F).
lemma valid (hd : Stationed d) (hm : PortEnvironment.Armor d patch m) (hf : SignalWave f) :
    Packet.Valid scene cue ⟨m, f⟩ where
  signal := by
    obtain ⟨l, o, u, L, U⟩ := signal_gaps tight_ok
    have h : (cost 308)⁻¹ ≤ PortEnvironment.Watch.gap := by tfast
    exact ⟨_, _, _, l, o, u, h.trans L, h.trans U, cpowN_pos _, tall, _, by tfast, hf⟩
  bill := by
    have h := hm.loan
    rw [hd.tier] at h
    exact (h.restrict thick_sub).mono (show cost 307 ≤ _ by tfast)
  symm _ _ _ _ := hm.symm _
  trace _ _ _ _ := hm.trace _
  plane x hx t ht := by
    have h := hm.plane (by rw [hd.tier]; decide) (t, x)
    rw [hd.Y] at h
    change _ *ᵥ (brief.F x t *ᵥ O2.spin x) = _
    rw [← together hx (scan_suffix ht)]
    exact h
  supported x _ _ _ h := by
    have e := (hm.support h).2
    rw [hd.tier, ite_eq_right (by decide)] at e
    exact cstep_one_of_one_le (by linarith only [e])

wvariable ReferenceMotion.Days
variable [YardLaws]

-- Compact output permits matching on whole suffix.
lemma receive (hd : Stationed d) (hm : PortEnvironment.Armor d patch m) (hf : SignalWave f) :
    ∃ v, Allows true v ∧ Matches d (cash m f) (response true v) := by
  have h := valid hd hm hf
  obtain ⟨v, hv⟩ := fast_issue _ h
  refine ⟨v, fast_allows hv, fun x hx t ht w hw => ?_⟩
  rw [show response true v x = _ from funext (fast_response h hv hx)]
  by_cases e : t ∈ scan
  · exact Loan.deviator (((hv.error x hx).fare ⟨.inl (narrow hd e hw),
      fun _ hz => (stable hd ht.1 hw hz).mpr e⟩).mono (by unfold changeDue; tfast))
  · refine ((LineExtensionBound.zero _).mono change_nonneg).congr ?_
    intro z hz
    have no := mt (stable hd ht.1 hw hz).mp e
    have hs := suffix_screen le_rfl (suffix_stable ht (hd.step ht.1 hw hz))
    simp only [hv.compact x hx _ hs (fun he => no (watch_scan he)), cash,
      off hf no, zero_smul, sub_zero, deviator_zero]

wvariable Depth₁ Shape Hosted Motor.Canteen Circle Isle.Theory Law Assigned
variable [Sold]

lemma fast {s} (hs : s ≠ Stage.duo) :
    ∃ m, (desk s).Masked m ∧ ∀ w, (desk s).Fast w → Rebate s (broadcast m w) := by
  have e : s.launch.site = 2.5 := by cases s; rfl; rfl; exact (hs rfl).elim
  obtain ⟨m, hm, armor⟩ := Hosted.loaded s patch (by rw [e]; exact beacon)
  refine ⟨m, hm, fun w hw =>
    Isle.Sells.waves portfolio (Hosted.desk_world s).office (fun i => ?_)⟩
  have hd := station s
  have hi : SignalWave (w i) := by
    have h := hw i
    rw [ProbeBudget.high, uses_tight hs, hd.tier] at h
    exact h
  obtain ⟨v, hv, h⟩ := receive hd (armor i) hi
  exact ticket hd (present hd (hm i) hi) (quiet hi) hv h

end Waves

/-! ## The delivery contract -/

wvariable Recipe ReferenceMotion.Days FarApart GridOK Cadence.Calendar Depth₁
wvariable BufferedCylinder.Dates BufferedCylinder.PaidOK
  YardLaws ClockAgreement.ShortGates Plate.Work
wvariable Plate.CurrentLaws Plate.OnScreen Tension.SetUp
wvariable Shape Hosted Motor.Canteen Circle Isle.Theory Law Assigned
variable [Planned] [Sold]

theorem ready : Ready where
  deployment := Sold.deployment
  bias := bias (station .ghost)
  slow h := (RoundTrip.slow (station _) h).2
  fast hs := by
    obtain ⟨m, h, h'⟩ := Waves.fast hs
    exact ⟨m, h, fun w hw => (h' w hw).2⟩

end

public theorem deliver [Isle.Theory] :
    WStep (ReferenceMotion.Days FarApart GridOK Cadence.Calendar
      Depth₁ BufferedCylinder.Dates BufferedCylinder.PaidOK
      YardLaws Plate.OnScreen Plate.Work Plate.CurrentLaws ClockAgreement.ShortGates
      Designed Assigned Planned Sold Tension.SetUp
      Hosted Shape Motor.Canteen StressInverse.Law) (: Ready) := by
  filter_upwards with p
  intros
  obtain ⟨r, rfl⟩ := Designed.eq
  exact ready

end PressureFeedback.CoupledStages.Reserve.Wayfare

end

end OAI.MathematicalPhysics.NavierStokes
