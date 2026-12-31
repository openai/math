module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ReserveItinerary
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting

/-!
# Clearing the lanes

Clearance in `Airspace.Clear`, for observation regions and the
outgoing trips (the latter are booked close enough to baseline).

Perhaps least obvious is clearance in the broad buffer around the
parent paths; seal derivative costs alone needn't cover this. Use
local inversion to shift labels: the return analysis applies to an
entire label ball.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Airspace

open StableCascade Analysis.AsymptoticField Set Metric
open scoped FastCol
open Slot TwoRegionControl Guard Transfer PacketTravel Return Return.Baseline

section
variable [Scale] [Params] [FarApart]

open scoped Matrix Matrix.Norms.Elementwise

private abbrev rate := fee 266
private abbrev r := Guard.micro 266.5
private abbrev loss := fee 266.1

/-- Local inversion at the parent rates. -/
private theorem fill {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularOn f TwoRegionControl.coveBall)
    (hj : ∀ x ∈ TwoRegionControl.coveBall, JetBound (closedBall 0 rate⁻¹) f x rate)
    {z} (hz : z ∈ TwoRegionControl.coveBall) (det : rate⁻¹ ≤ ‖(jacobianWithin univ f z).det‖) :
    closedBall (f z) Repinning.pad ⊆ f '' TwoRegionControl.coveBall := by
  have sub : closedBall z r ⊆ TwoRegionControl.coveBall :=
    Thick.closedBall (by tfast) _ hz
  have pos : 0 < rate⁻¹ := by tfast
  have nd := norm_pos_iff.mp (pos.trans_le det)
  have lower := (hj z hz).dirDerivWithin_lower pos nd (K := loss)
    ((mul_le_mul_of_nonneg_right (inv_anti₀ pos det) (by tfast)).trans (by tfast))
  intro u hu
  exact image_mono sub (hf.fill_closedBall TwoRegionControl.isOpen_coveBall hj pos sub (by tfast)
    (surjective_dirDerivWithin nd) lower (by tfast)
    ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) (by tfast)).trans (by tfast)))

omit [Scale] [FarApart] in
private theorem pad_eq : Repinning.pad = Guard.micro 267 := (Real.exp_neg _).symm

omit [Params] [FarApart] in
private theorem steady {x y : AsymptoticVector3}
    (hx : 1 < ‖x‖) (hy : y ∈ closedBall x 1) : ‖y‖ = ‖x‖ :=
  um_eq_of_near ((mem_closedBall_iff_norm.mp hy).trans_lt hx)

variable [Guard.Rooms]

private theorem wide {x t} (h : closedBall x 1 ⊆ space t) : Clear t x :=
  ⟨h (mem_closedBall_self zero_le_one),
    (closedBall_subset_closedBall (by tfast)).trans h, fun _ => h⟩

private theorem tight {t x} (late : TwoRegionControl.tReset < t)
    (h : closedBall x (Guard.micro 267) ⊆ space t) :
    Clear t x :=
  ⟨h (mem_closedBall_self (by tfast)), h, fun k => (late.not_ge k).elim⟩

variable [Guard.Keel] [BufferedCylinder.Day] [Guard.Patch] [Guard.Shoal]

omit [FarApart] in
private theorem outside {t x} (hx : ‖x‖ < ‖Rc‖)
    (h : t ∈ Guard.dSpan → 0 < Rooms.d t x → False) : x ∈ space t :=
  ⟨hx, fun d => le_antisymm (le_of_not_gt (h d)) (Shoal.main.range d x).1⟩

private theorem send (t) {x} (hx : x ∈ VJet.cshell) :
    Clear t (Repinning.sendAt x) := by
  refine wide fun y hy => ?_
  have eq := Repinning.norm_sendAt hx
  have e := (steady (by rw [eq]; tfast) hy).trans eq
  exact outside (e.trans_lt (by tfast)) fun d h =>
    (Shoal.main_small d h).not_gt (by rw [e]; tfast)

private theorem shell {t x} (ht : t ≤ TwoRegionControl.tBack)
    (lo : ‖Guard.dRad‖ < ‖x‖) (hi : ‖x‖ < ‖Rc‖) :
    Clear t x := by
  refine wide fun y hy => ?_
  have e := steady (lt_trans (by tfast) lo) hy
  refine outside (e.trans_lt hi) fun d h => lo.not_ge ?_
  rw [Shoal.parked ⟨d.1, ht.trans Shoal.parking.1⟩] at h
  exact e ▸ Guard.round_outer (by tfast) h

private theorem receive {s x} (hs : s ∈ Ports.hours) (hx : x ∈ VJet.cball) :
    Clear (Slot.phi s) (Repinning.receiveAt (Slot.phi s) x) := by
  have late : Guard.switchTime ≤ Slot.phi s := Slot.phi_mono
    ((Ports.mem_hours.mp hs).1.lower (by norm_num)
      (by rw [sub_neg_eq_add, zero_add, norm_one]; exact Ports.leftMargin_lt_one.le)).le
  have back := Shoal.parking.1.trans (Shoal.parking.2.trans late)
  refine tight (watch.reset_back.trans_le back) fun y hy => ?_
  have c : ‖Slot.center (Slot.phi s)‖ ≤ 1 := by
    rw [Slot.norm_center, Slot.phi, add_sub_cancel_left, norm_div, div_eq_mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Ports.norm_hours hs) (by tfast)).trans (by tfast)

  have tiny : ‖y - Slot.center (Slot.phi s)‖ ≤ ‖Guard.rf * Slot.rStar‖ := by
    refine um_trans ((mem_closedBall_iff_norm.mp hy).trans (by tfast)) ?_
    rw [Repinning.receiveAt, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (VJet.norm_cball hx)).trans (by tfast)
  refine outside ((um_transfer c tiny (by tfast)).trans_lt (by tfast)) fun d h => ?_
  have below := Shoal.separation ⟨back, d.2⟩ h
  have lt := col_lt zero_le_one (below.trans_eq norm_one.symm)
  exact tiny.not_gt (Shoal.pocket_clear ⟨late, d.2⟩ lt)

variable [Capacity] [Nominal] [Slot.Stress] [Event] [Commission] [Baseline] [BaselineLaw] [Stations]

omit [Guard.Rooms] [Guard.Shoal] [BufferedCylinder.Day] [Stations] [Guard.Patch] [Guard.Keel] in
private theorem seats {t x} (ht : t ∈ parentTimes) (hx : x ∈ Repinning.parentPad t) :
    x ∈ chart.parent t '' TwoRegionControl.coveBall := by
  obtain ⟨z, hz, d⟩ := hx
  have ride := BaselineLaw.diagnoses.parent
  apply fill (ride.reg _ ht) (ride.jet _ ht) hz _ d
  rw [(BaselineLaw.diagnoses.volumes (by tfast)).parent _ ht z hz]
  tfast

/-- Shift the label: this pad-point is on *some* parent trip, so
it has high pocket cutoff as at year endpoint. -/
private theorem pocket {t x} (ht : t ∈ parentTimes) (hx : x ∈ Repinning.parentPad t) :
    ‖Rooms.e t x - 1‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := seats ht hx
  let y s := chart.parent s z
  let p : CCurve AsymptoticVector3 := ⟨y, fun s => (combo + regular) s (y s)⟩
  have ride := BaselineLaw.diagnoses.parent
  have ref := ride.traj z hz
  have tracks : p.Tracks parentTimes Guard.toll Keel.v := by
    have d := ride.sound.ni.comp (NearlyInternalOn.id.prod ref.ni)
      (fun t h => ⟨h, z, hz, mem_closedBall_self (by tfast)⟩)
    refine ⟨⟨ref.ni, d, ref.deriv⟩, fun s h => ?_⟩
    rw [norm_sub_rev]
    exact (Stations.clear s h z hz).1
  have final : Rooms.e 1 (y 1) = 1 := by
    have late : 1 ∈ Icc Guard.switchTime Slot.last :=
      ⟨Guard.switchTime_lt_one.le, Slot.one_lt_last.le⟩
    have e : 1 ∈ Guard.eSpan := ⟨ht.1.trans ht.2, late.2⟩
    refine (Shoal.pocket.range e _).2.eq_or_lt.resolve_right (fun h => ?_)
    have pole := Shoal.pocket_clear late h

    rw [Guard.SeePole, Slot.center_one, sub_zero] at pole
    apply pole.not_ge
    unfold y
    rw [Stations.berth hz, norm_smul]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
      (norm_nonneg _)).trans (by tfast)
  have hold : ‖Rooms.e 1 (y 1) - Rooms.e t (y t)‖ < 1 :=
    Shoal.pocket.holds ht.2 (Icc_subset_Icc ht.1 Slot.one_lt_last.le)
      (tracks.mono (Icc_subset_Icc ht.1 le_rfl))
  rwa [final, norm_sub_rev] at hold

private theorem parent {t x} (ht : t ∈ parentTimes) (hx : x ∈ Repinning.parentPad t) :
    Clear t x := by
  refine tight (watch.reset_back.trans_le ht.1) fun y hy => ?_
  have mem : y ∈ Repinning.parentPad t := by
    rw [← pad_eq] at hy
    exact thick_tube _ hx hy
  refine outside ?_ fun _ h =>
    (Shoal.separation ⟨ht.1, ht.2.trans Slot.one_lt_last.le⟩ h).ne (um_eq_one (pocket ht mem))
  obtain ⟨w, hw, rfl⟩ := seats ht mem
  exact (BaselineLaw.diagnoses.parent_loc t ht w hw).trans_lt (by tfast)

end

theorem lane :
    WStep (FarApart Guard.Shoal BaselineLaw Stations) (: Lane) := by
  filter_upwards
  intros
  refine ⟨?_, shell, pocket⟩
  rintro t x (⟨y, hy, rfl⟩ | ⟨⟨s, hs, rfl⟩, y, hy, rfl⟩ | ⟨ht, y, hy, rfl⟩ | ⟨ht, hx⟩)
  · exact send t hy
  · exact receive hs hy
  · have e : ‖TwoRegionControl.ofSide y‖ = ‖TwoRegionControl.rSide‖ := Repinning.norm_side hy
    exact shell ht.2 (by rw [e]; tfast) (by rw [e]; tfast)
  · exact parent ht hx

theorem dispatch :
    WStep (FarApart Lane Capacity) (: Dispatch) := by
  filter_upwards
  intros
  constructor
  intro T u b v w c h k
  have late {i s} (hs : s ∈ abroad (some i)) {t} (ht : t ∈ Leg.issue.full)
      (d : t.col ∈ parentTimes) :
      (T.side .issue i).pos t s ∈ Repinning.parentPad t.col := by
    obtain ⟨z, hz, f, -⟩ := h.cove i s hs
    rw [f t ht d.1]
    refine ⟨z, hz, ?_⟩
    rw [mem_closedBall_iff_norm, norm_sub_rev]
    exact k.parent _ d z hz
  constructor
  · intro i s hs t ht
    have date := Booking.dates_issue.mem ht
    apply Lane.watch
    rcases le_total t.col TwoRegionControl.tBack with pre | post
    · have sw : t.col ∈ TwoRegionControl.swTime := ⟨le_trans Guard.turn_lt_dStart.le date.1, pre⟩
      have loc := h.shear_loc .issue (.inr rfl) i s hs t ht sw
      rw [← Assembly.of_to ((T.side _ i).pos t s)]
      exact Repinning.watch_side sw (mem_ball_zero_iff.mpr (loc.trans_lt (by tfast)))
    · exact Repinning.watch_parent ⟨post, date.2⟩ (late hs ht ⟨post, date.2⟩)
  · intro i s hs x hx
    have ht : 1 ∈ Leg.issue.full := right_mem_Icc.mpr Booking.dates_issue.slot.le
    have d : 1 ∈ parentTimes := ⟨watch.back_one.le, le_rfl⟩
    have pad := late hs ht
    rw [Hyper.col_one] at pad
    rw [← pad_eq] at hx
    exact Lane.pocket d (thick_tube _ (pad d) hx)

end StableCascade.Airspace

end

end OAI.MathematicalPhysics.NavierStokes
