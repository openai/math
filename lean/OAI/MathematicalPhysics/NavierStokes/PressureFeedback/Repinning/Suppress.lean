module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.PortEstimatesAndLift
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.TaylorMatching

import OAI.Analysis.NormEstimates.Triangle
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active

/-! # Baseline aperture accuracy and the suppression estimates

Two estimates of the booking errors. They apply abstractly
under station classes. See `Register` for constructing the station.

The residual from re-booking splits:

* gap added in lifting the low degree delivery,
* missed main command of the **new** rule booking.

The first term applies even near the last slot time, where inferring
derivative smallness by interpolation would be too expensive. Instead
this gap was arranged to involve only high-degree terms; by the slot
lift estimates it is power-small after sizing down, and this can be
done *after differentiating*. For the second gap we have a global
temporal scale and can work directly from value suppression of any
legitimate commission wave.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField PressureFeedback Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open VJet MovingDomain TwoRegionControl Slot Transfer Return
open NominalLaunch
open scoped Fast

/-! ## Baseline aperture accuracy

Here we pass both shell readings away from the transfer radii to the
fixed radius used thereafter for all station increments. No further
accuracy losses.
-/

namespace Aperture

abbrev step := radius / Rc

theorem pos : 0 < radius := div_pos Rc_pos (cpowN_pos _)

/-- Same inward aperture in transfer variables. -/
theorem receive_cin [HarmFrame] {t : 𝓡} {b} (h : NearlyInternalOn (b ∘ receiveAt t) cball) :
    receive t b = cin highPort step 1
      (fun x => Nscl⁻¹ • b (Slot.center t + rStar • x)) := by
  have g := Reader.ball.apply_smul highPort h Nscl⁻¹
  have loc : rStar * step = radius / Nscl := by
    unfold step rStar
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ Rc_pos.ne']
  rw [cin]
  simp only [smul_smul, loc]
  rw [one_div, step, inv_div, ← div_div_div_cancel_right₀ Nscl_pos.ne' Rc radius]
  change _ = cscale _ (Reader.ball.apply _ (Nscl⁻¹ • (b ∘ receiveAt t)))
  rw [g, map_smul]
  rfl

wvariable FarApart Transfer.Proper Transfer.Foundation
variable [NearlyInternal.ColKernelTheory]

theorem inward [HarmColRecovery] [HarmFrame] {s} (hs : s ∈ Icc 0 last) :
    receive (phi s) (Transfer.source (phi s)) + receive (phi s)
      (fun _ => boost) = Transfer.delivery s := by
  have h₁ : 1 ≤ phi s := phi_zero ▸ phi_mono hs.1
  have e : Transfer.source (phi s) = Transfer.combo (phi s) := by
    funext x
    rw [Transfer.source, Proper.fade_late (watch.back_one.le.trans h₁), one_smul]
  have n : NearlyInternalOn (Transfer.combo (phi s) ∘ receiveAt (phi s)) cball :=
    (Transfer.combo_induced (Transfer.reading_mem hs)).v_regular.ni.comp
      ((NearlyInternalOn.const _).add ((NearlyInternalOn.const _).smul .id)) (mapsTo_univ ..)
  rw [e, ← receive_add n (.const _), receive_cin (n.add (.const _))]
  unfold Transfer.delivery inhale
  simp only [Pi.add_apply, lab_term]
  apply cin_indep highPort (div_pos pos Rc_pos) (by norm_num) _ (Transfer.clear hs).vacuum
  have u : step ≤ 1 / 8 := (col_lt (by norm_num) (by tfast)).le
  have sub : eball step ⊆ Transfer.cavityBall := fun _ hx => lt_of_lt_of_le hx u
  have v := (Transfer.clear hs).vacuum
  exact ⟨v.regOn.mono sub, fun _ h => v.cdiv _ (sub h), fun _ h => v.ccurl _ (sub h)⟩

theorem outward [HarmColOutgoing] {s} (hs : s ∈ Icc 0 last) :
    send (Transfer.source s) = exhaleR highPort (Transfer.source s) :=
  cout_indep _ readRad_pos (Transfer.emits hs.2) (col_lt pos.le (by tfast)).le _

end Aperture

section
wvariable Transfer.Proper Transfer.Lift Receipt

/-- Incoming exterior channel at baseline. Early muting lets us
ignore the truncation at child startup. -/
theorem child_base (t) :
    child Base.outgoing t = Transfer.outgoing (warp (psi t)) := by
  rw [Receipt.outgoing]
  rcases lt_or_ge t 1 with h | h
  · have g : psi t ≤ 0 := psi_le.mpr (h.le.trans_eq phi_zero.symm)
    have launch : 0 ≤ Nominal.launch :=
      le_trans (by norm_num [TwoRegionControl.tTurn]) Proper.launch.1.le
    rw [child_before h, Lift.early _ (((warp_le _).trans g).trans launch)]
  · exact child_after h

end

omit [Scale] p in
theorem accuracy [HarmColRecovery] [HarmFrame] [HarmColOutgoing] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Transfer.Proper Transfer.Foundation Receipt Transfer.Lift) (: Biases) := by
  filter_upwards
  intros
  constructor
  · intro t ht
    rw [Receipt.regular, Receipt.source, Aperture.inward ht,
      Return.fee, ← Real.exp_neg]
    exact Lift.regular_match t ht
  · intro t ht
    rw [Receipt.source, Ports.outward, child_base, Receipt.outgoing, Aperture.outward ht,
      Return.fee, ← Real.exp_neg]
    exact Lift.exterior_match t ht

/-! ## Early command widths

Here the prices are needed even on arbitrary differences, normalized
by an arbitrarily small clip gap. Use a width covering the early
programs (including feedback), and interpolate *on this width*.
This yields derivative costs small enough for history pricing.
-/

section

open Metric Program

abbrev coarse := fee 290
abbrev beats : Set 𝓡 := closedBall 0 coarse⁻¹

variable {n m : ℕ}

structure Broad (f : Wave n) : Prop where
  reg : Regular f
  jet : ∃ C, ∀ t, JetBound beats f t C

namespace Broad

variable {f g : Wave n} {A : ℝ}

theorem active {a b} (h : Active a b f A) (hA : A ≤ coarse) : Broad f :=
  ⟨h.reg, _, (h.weaken hA).jet⟩

theorem sub (h : Broad f) (k : Broad g) : Broad (f - g) :=
  have ⟨_, j⟩ := h.jet
  have ⟨_, j'⟩ := k.jet
  ⟨h.reg.sub k.reg, _, fun t => (j t).sub (j' t)⟩

theorem clm (h : Broad f) (L : Col (VJet n) →L[𝓡] Col (VJet m)) :
    Broad (fun t => L (f t)) :=
  have ⟨_, j⟩ := h.jet
  ⟨h.reg.clm L, _, fun t => (j t).clm L⟩

private theorem dot {t} (h : JetBound beats f t A) :
    JetBound beats (deriv f) t (coarse * A) := by
  rw [deriv_as_dirDerivWithin, mul_comm]
  simpa only [norm_one, one_mul, div_inv_eq_mul] using
    h.dirDerivWithin_ball (inv_pos.mpr (Real.exp_pos _)) 1

variable [FarApart] {d : Dial}

private theorem hist (hd : d.OK) (hr : Regular f) (hj : ∀ t, JetBound beats f t A) :
    PathExtensionBound d.clock f (coarse * A) :=
  (hd.smooth_pair (by tfast) (by tfast) hr
    (fun t => (hj t).mono_set fun _ hv => mem_closedBall_zero_iff.mpr hv)).2

/-- On this class all value bounds are super-sharp (`RegularOn.interp`).
So it suffices to pay the coarse width twice for a history price
with two derivatives. No slot-dependent width loss. -/
theorem hist2 (h : Broad f) (hd : d.OK) (hs : ∀ t, ‖f t‖ ≤ A) :
    Hist2 d.clock f (coarse * (coarse * A)) := by
  obtain ⟨_, hj⟩ := h.jet
  have j t : JetBound beats f t A :=
    h.reg.interp isOpen_univ subset_rfl
      JetThick.univ.step (fun y _ => hj y)
      (fun y _ => hs y) t trivial
  have h₁ := hist hd h.reg j
  apply Hist2.pack
  · exact h₁.val.mono (le_mul_of_one_le_left h₁.val.nonneg (by tfast))
  · refine hist hd ?_ fun t => dot (j t)
    rw [deriv_as_dirDerivWithin]
    exact h.reg.cd uniqueDiffOn_univ _

/-- Multiply by coarse cutoff before t=.102. -/
theorem trace (h : Broad f) (hd : d.OK)
    (hs : ∀ t, tTurn ≤ t → ‖f t‖ ≤ A) :
    ∃ w, PathExtensionBound d.clock w (coarse * (coarse * A)) ∧ EqOn w f (Ici 0.102) := by
  let k := cramp tTurn (1 / 500)
  have kj (t) : JetBound beats k t 1 :=
    (cramp.jetNorm (r := coarse⁻¹) (by tfast)).mono_set fun _ hv =>
      mem_closedBall_zero_iff.mp hv
  obtain ⟨_, hj⟩ := h.jet
  have b : Broad (fun t => k t • f t) :=
    ⟨(cramp.reg _ _).smul h.reg, _, fun t => (kj t).smul (hj t)⟩
  refine ⟨_, (b.hist2 hd ?_).toPathExtensionBound, ?_⟩
  · intro t
    rcases le_total tTurn t with ht | ht
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (kj t).norm).trans (hs t ht)
    · rw [show k t = 0 from cramp.left (by norm_num) ht, zero_smul, norm_zero]
      exact (norm_nonneg _).trans (hs _ le_rfl)
  · intro t ht
    change k t • f t = _
    rw [show k t = 1 from cramp.right (by norm_num)
      (le_trans (by norm_num [tTurn]) (mem_Ici.mp ht)), one_smul]

end Broad
end

variable {t : 𝓡} {d : Dial}

namespace Suppress

/-! ## Gap -/

section

wvariable FarApart Capacity.PortLaw Transfer.Delivered
variable [HarmColShift]

theorem gap_le (ht : t ∈ hours) {R} (hr : ‖R‖ ≤ ‖alcove‖) :
    ‖resize R (Transfer.gap t)‖ ≤ bias := by
  apply (Transfer.tiny_gap (hours_subset_band ht) ?_).trans (by tfast)
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hr (norm_nonneg _)).trans (by tfast)

theorem gap_pathExtensionBound (hd : d.OK) :
    PathExtensionBound d.clock (fun t => resize narrow (Transfer.gap t)) Transfer.liftError := by
  have r : ‖narrow / Rc‖ ≤ Real.exp (-p.S 1050) := by tfast
  refine hd.smooth_pathExtensionBound ((Transfer.gap_high.reg.mono hours_subset_band).clm _)
    (fun t ht => ((Transfer.gap_high.jet t (hours_subset_band ht)).mono_set (hours_widths ht)).clm _)
    (fun _ ht => Transfer.tiny_gap (hours_subset_band ht) r) ?_
  intro t ht
  have diff := (Transfer.gap_high.jet t (hours_subset_band ht)).reg.diff.hasDerivAt
  rw [show deriv (fun t => resize narrow (Transfer.gap t)) t = resize narrow (deriv Transfer.gap t)
      from ((resize narrow).hasFDerivAt.comp_hasDerivAt _ diff).deriv]
  refine Transfer.tiny_scale ?_ (Transfer.gap_high.der t (hours_subset_band ht)) r
  rw [← ((ccut degree).hasFDerivAt.comp_hasDerivAt _ diff).deriv,
    show _ ∘ Transfer.gap = 0 from funext Transfer.cut_gap, deriv_zero, Pi.zero_apply]

end

/-! ## Main prescription error -/

/-- Shaved residual on any new return booking. -/
abbrev save := (fee 1020)⁻¹

section

wvariable Capacity.PortLaw

theorem cut_two [HarmColShift] (j : Col (VJet 2)) :
    ccut highPort (ccut degree j) = ccut highPort j :=
  ccut_ccut j ((min_le_left ..).trans two_le_degree)

wvariable FarApart Playback

/-- At the station port size, error of the given wave against
the main plan; need not yet be small before resizing. -/
def miss (w : Program.Wave degree) (t) :=
  ccut highPort (w t) - ccut highPort (cscale Rc (plans.main t))

local notation "call" => Commission.rule.respond

variable {b : TwoRegionControl.Wind} {a : Anchor}

omit [Capacity.PortLaw] in
theorem miss_broad (hb : Breeze b) (ha : a ∈ anchorBox) :
    Broad (miss (call b a)) :=
  ((Broad.active (Playback.plays.adm.active hb ha) (by tfast)).clm (ccut highPort)).sub
    (((Broad.active Playback.good.main (by tfast)).clm (cscale Rc)).clm (ccut highPort))

variable [HarmColShift]

theorem miss_le (hb : Breeze b) (ha : a ∈ anchorBox) (ht : tTurn ≤ t) :
    ‖resize narrow (miss (call b a) t)‖ ≤ Transfer.liftError := by
  rcases le_total tBack t with h | h
  · have hr := watch.reset_back.le.trans h
    rw [miss, (Playback.plays.adm.active hb ha).after h, Playback.good.main.after hr]
    simpa only [map_zero, sub_zero, norm_zero] using (Real.exp_pos _).le
  have main : ‖resize mainRadius (miss (call b a) t)‖ ≤ Transfer.liftError := by
    rw [miss, resize, map_sub, ← ccut_cscale, ← ccut_cscale,
      cscale_cscale, mul_div_cancel₀ _ Rc_pos.ne', ← cut_two, ← map_sub]
    exact (shrinks_norm (norm_ccut_le ..) _).trans
      ((Playback.plays.performs.issues hb ha).main t ⟨ht, h⟩)
  have u : ‖narrow / mainRadius‖ ≤ 1 := by tfast
  have v := (shrinks_norm (norm_cscale_le_one u highPort) _).trans main
  rwa [resize, cscale_cscale, div_mul_eq_mul_div, mul_div_cancel₀ _ (cpowN_pos _).ne'] at v

/-- A cleared history for the miss itself, after the beacon turn.
Also used to calibrate the nominal score and its derivative. -/
theorem miss_trace (hb : Breeze b) (ha : a ∈ anchorBox) (hd : d.OK) :
    ∃ w, PathExtensionBound d.clock w save ∧
      EqOn w (fun t => resize narrow (miss (call b a) t)) (Ici 0.102) := by
  have h := (miss_broad hb ha).clm (resize narrow)
  obtain ⟨m, hm, e⟩ := h.trace hd (fun _ ht => miss_le hb ha ht)
  exact ⟨m, hm.mono (by tfast), e⟩

end

/-! ## Port identities

These are exact globally in the port vector space.
-/

section
wvariable Receipt Return.Baseline

variable {c : Clip} {a : Chart}

omit [Baseline] in
theorem effective_eq (t) :
    Base.effective t = ccut highPort (Event.H t) - miss order t := by
  rw [Receipt.effective, Transfer.effective, map_sub, miss, order]
  rw [sub_sub_eq_add_sub, add_sub_right_comm]

/-- Suppression `miss + gap` on the full course difference. -/
theorem residual (h : Course c a) (t) :
    Base.regular t + Base.repin c t - Base.effective t =
      miss (issueWave c a) t + Transfer.gap t := by
  rw [Receipt.regular, Transfer.payload, h.match_eq, effective_eq, miss, miss, map_sub]
  abel

end

wvariable FarApart Capacity.PortLaw Playback Courses Receipt Transfer.Delivered
variable [HarmColShift]

theorem suppressed (hd : d.OK) {c} (hc : Small c (fee 302)⁻¹) :
    ∃ w, PathExtensionBound d.clock w save ∧ ∀ t ∈ hours ∩ Ici 0.11, w t =
      resize narrow (Base.regular t + Base.repin c t - Base.effective t) := by
  obtain ⟨a, h⟩ := Courses.issue hc
  obtain ⟨m, hm, at_m⟩ := miss_trace h.breeze h.box hd
  refine ⟨_, hm.add_same ((gap_pathExtensionBound hd).mono (by tfast)) hd.clock, ?_⟩
  intro t ht
  rw [at_m (Ici_subset_Ici.mpr (by norm_num) ht.2), residual h, map_add]
  rfl

theorem normalized (hd : d.OK) {c c'} (hc : Small c (fee 302)⁻¹)
    (hc' : Small c' (fee 302)⁻¹) {s : 𝓡} (hs : (fee 1001)⁻¹ ≤ ‖s‖) :
    Hazy d (s⁻¹ • (Base.repin c' - Base.repin c)) := by
  obtain ⟨_, h, e⟩ := suppressed hd hc
  obtain ⟨_, h', e'⟩ := suppressed hd hc'
  refine ⟨_, ((h'.sub_same h hd.clock).const_smul s⁻¹).mono ?_, ?_⟩
  · rw [norm_inv]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by tfast) hs) (by tfast)).trans (by tfast)
  · intro t ht
    simp only [Pi.smul_apply, Pi.sub_apply]
    rw [e _ ht, e' _ ht, ← map_sub, sub_sub_sub_cancel_right,
      add_sub_add_left_eq_sub, map_smul]

theorem hazy (hd : d.OK) {x b} (h : Resident d x b) :
    Hazy d (x.H - x.model) := by
  obtain ⟨_, m, e⟩ := suppressed hd h.cheap.bill.small
  refine ⟨_, m.mono (by tfast), fun t ht => (e t ht).trans ?_⟩
  apply congrArg
  rw [Pi.sub_apply, ← h.pinned]
  simp only [Pack.H, Pack.model, Pack.effective, Pi.add_apply, Pi.sub_apply]
  abel

variable [Profile] [Transfer.Lift]

theorem resident (hd : d.OK) (pin : Icc tEnter tBack ⊆ d.pin)
    {x b} (h : Resident d x b) :
    Air d x where
  reg := (Profile.report hd).reg.add_same (h.cheap.bill.h.mono (by tfast)) hd.clock
  model := (Profile.report hd).model.add_same ((h.cheap.effective hd).mono (by tfast)) hd.clock
  out := (Profile.report hd).outgoing.add_same (h.cheap.bill.j.mono (by tfast)) hd.clock
  mute t ht hs :=
    (congrArg₂ (· + ·) (Profile.mute t ht hs) (h.cheap.bill.mute t ht hs)).trans (add_zero _)
  haze := hazy hd h
  main t ht := by
    have u : t ∈ Icc tEnter tBack :=
      ⟨le_trans (by norm_num [tEnter, tTurn]) ht.1, ht.2⟩
    rw [Pack.model, Receipt.effective, Pack.effective, Pi.add_apply, Pi.sub_apply,
      h.balanced.pin (pin u), sub_self, add_zero, Lift.main _ _ ht.2]
  minus t ht := by
    have u : t ∈ Icc tEnter tBack :=
      ⟨le_trans (by norm_num [tEnter, tGap]) ht.1,
        ht.2.trans (le_trans (by norm_num [tLoad, tTurn]) turn_lt_back.le)⟩
    have s : t ∈ hours := Icc_subset_hours
      ⟨enter_pos.le.trans u.1, (u.2.trans watch.back_one.le).trans one_lt_last.le⟩
    obtain ⟨a, e⟩ := Courses.issue (c := x.clip) h.cheap.bill.small
    have comm := e.held u
    rw [Pi.add_apply] at comm
    rw [Pack.H, Pi.add_apply, h.balanced.pin (pin u), h.pinned, comm]
    beta_reduce
    rw [issueWave, (Playback.plays.performs.issues e.breeze e.box).gap t ht,
      cut_two, add_sub_cancel_left]
    exact gap_le s le_rfl

end Suppress

omit [Scale] p in
theorem airs [HarmColShift] :
    WStep (FarApart Capacity.PortLaw Playback Courses
      Receipt Transfer.Delivered Profile Transfer.Lift)
      (: Airs) := by
  filter_upwards
  intros
  exact ⟨Suppress.resident, Suppress.normalized⟩

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
