module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.GapComposition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Program.RegularCommand
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.Guard

open Analysis.AsymptoticField Set
open scoped FastCol

open Transfer VJet
open scoped FastVJet

/-! ## Accreditation and the window -/

public section

section
variable [Scale] [Params] [Capacity] [Event]

/-- Through onset, our regular field is an accredited play. -/
class Songs [Program.Script] : Prop where
  songs : ∃ c ∈ JoinedLayer.controlBox, ∀ s, s ≤ Slot.onset → regular s = Program.play c s

def LightBeat (s : 𝓡) : Prop := ∀ x ∈ Guard.unitDisk, VGap regular 0 (Guard.logCost 168) s x

/-- Postmap through minus; cheap elsewhere in the window. -/
class WindowSkate : Prop where
  minus : Guard.Glide regular Guard.sSpan ‖Guard.sRad‖
  outer {s} : s ≤ TwoRegionControl.tBack → s ∉ Ioo Guard.sStart Guard.sEnd → LightBeat s

end

section
open JoinedLayer Program

theorem songs_step :
    WStep (Caption Echo) (: Songs) := by
  filter_upwards
  intros
  constructor
  refine ⟨Final.control, Caption.control, fun s hs => ?_⟩
  rw [regular, Echo.agree s hs, ← Caption.score s]
  rfl

end

end

section
open Metric

variable [Scale] [Params] [HarmCol] {d : ℕ}
variable [Capacity] [Event] [FarApart] {s : 𝓡}

theorem LightBeat.port (j : Col (VJet d))
    (eq : regular s = fun x => ceval j (Rc⁻¹ • x))
    (h : ‖j‖ ≤ Guard.logCost 170) : LightBeat s := by
  intro x hx
  apply VGap.of_jetNorm_unit_zero (A := ‖j‖)
  · rw [eq]
    exact Slot.jet_spread_ball j (mem_closedBall_zero_iff.mp hx) (by tfast)
  · exact h.trans (by tfast)

theorem LightBeat.local_cost (j : Col (VJet d)) (eq : regular s = ceval j)
    (h : ‖j‖ * ‖Rc‖ ^ d ≤ Guard.logCost 168) : LightBeat s := by
  intro x hx
  have rc : 1 ≤ ‖Rc‖ := by tfast
  apply VGap.of_jetNorm_unit_zero _ h
  rw [eq]
  have i := JetBound.id_closedBall (mem_closedBall_zero_iff.mp hx)
  exact (NearlyInternal.CJet.ceval_of_le (JetBound.const j) i rc).mono_set
    (closedBall_subset_closedBall rc)

theorem LightBeat.small (j : Col (VJet 2)) (eq : regular s = ceval j)
    (h : ‖j‖ ≤ Guard.logCost 170) : LightBeat s :=
  LightBeat.local_cost j eq
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (by tfast))

end

section
open NominalLaunch TwoRegionControl

public theorem windowSkate_step [HarmCol] :
    WStep (FarApart RegularLink Receipt) (: WindowSkate) := by
  filter_upwards
  intros
  have gap {s} (hs : s ∈ Icc tGap tLoad) : regular s = VJet.ceval (Early.base.gap s) := by
    rw [RegularLink.gap s hs]
  constructor
  · have left : tGap ≤ Guard.sStart := by norm_num [tGap, Guard.sStart]
    have right : Guard.sEnd ≤ tLoad := by norm_num [tLoad, Guard.sEnd]
    obtain ⟨g, v, tether, h⟩ := Receipt.glide
    refine ⟨g, v, tether, fun s x hx => ?_⟩
    rw [VGap, gap (Icc_subset_Icc left right hx.1)]
    exact h s x hx
  · intro s hs hout
    by_cases hg : s ∈ Ioo tGap tLoad
    · exact LightBeat.small _ (gap (Ioo_subset_Icc_self hg)) (Receipt.cheap s hout)
    · refine LightBeat.port _ ?_ (RegularLink.issued.cost s hg)
      rw [RegularLink.command s hs]
      rfl

end

/-! ## Pricing the command -/

open Program

section
variable [p : Params]
wvariable Songs OnAccel MovingLoop.TrackMatches

theorem finale (s) (hs : s ∈ Guard.accelTime) :
    regular s = ceval (Meridian.zjet (MovingLoop.tone s)) := by
  obtain ⟨c, hc, h⟩ := Songs.songs
  rw [h s (hs.2.trans ChamberSolution.seam_onset.le), OnAccel.eq hc (Or.inl hs.1)]
  exact (MovingLoop.eval_tone s).symm

wvariable MovingLoop.Ready

theorem tail_light [FarApart] [HarmCol] (s) (hs : s ∈ Guard.accelTime) : LightBeat s := by
  apply LightBeat.local_cost _ (finale s hs)
  have h : ‖Meridian.zjet (MovingLoop.tone s)‖ ≤ 1 := (Build.accel_note.jet s).norm
  calc
    _ ≤ ‖Rc‖ ^ MovingLoop.voice := mul_le_of_le_one_left (by positivity) h
    _ ≤ ‖Rc‖ ^ p.K 1 := pow_le_pow_right₀ (by tfast) MovingLoop.Ready.bound
    _ ≤ _ := by tfast

end

section
wvariable FarApart Songs JoinedLayer.Tick OnRT OnTip OnFold
  BufferedCylinder.SignalOK Tip.CmdLaw FoldingLayer.CmdLaw

theorem packing [HarmCol] (s)
    (hs : s ∈ Icc TwoRegionControl.tBack ChargingGeometry.entry) : LightBeat s := by
  obtain ⟨c, hc, h⟩ := Songs.songs
  have e := h s (hs.2.trans JoinedLayer.Tick.arch.le)
  rcases le_total s BufferedCylinder.tEnd with l | l
  · exact LightBeat.small _ (e.trans (OnRT.eq hc (HyperfiniteJoining.Icc_subset_stage ⟨hs.1, l⟩)))
      ((BufferedCylinder.SignalOK.after.jet s).norm.trans (by tfast))
  rcases le_total s Slot.flip with m | m
  · exact LightBeat.small _ (e.trans (OnTip.eq hc (HyperfiniteJoining.Icc_subset_stage ⟨l, m⟩)))
      (((Tip.CmdLaw.active hc.1.1).jet s).norm.trans (by tfast))
  · exact LightBeat.small _ (e.trans (OnFold.eq hc (HyperfiniteJoining.Icc_subset_stage ⟨m, hs.2⟩)))
      ((FoldingLayer.CmdLaw.active.jet s).norm.trans (by tfast))

end

section
wvariable FarApart Event

private theorem free_pass (I : Set 𝓡) (h : ∀ s ∈ I, LightBeat s) : Guard.Glide regular I 0 := by
  have le : 1 ≤ Guard.logCost 168 := by tfast
  refine ⟨fun _ x => x, fun _ _ => 0, ?_, fun s x hx => ?_⟩
  · constructor
    · exact le
    · exact ⟨univ, isOpen_univ, subset_univ _, RegularOn.id.snd⟩
    · intro s x _
      filter_upwards with y
      change dirDerivWithin univ ((1, 0) : 𝓡 × AsymptoticVector3) (fun p => p.2) (s, y) = 0
      rw [dirDerivWithin_univ, fderiv_snd]
      rfl
    · exact fun _ _ _ => RegularAt.const _
    · intro s x _ v
      rw [dirDerivWithin_id_univ]
      exact le_mul_of_one_le_left (norm_nonneg _) le
    · intro s x _ v
      rw [dirDerivWithin_id_univ]
      exact le_mul_of_one_le_left (norm_nonneg _) le
    · intro s x _ v w
      rw [show dirDerivWithin univ w (fun y => y) =
        (fun _ => w) from funext fun _ => dirDerivWithin_id_univ w,
        dirDerivWithin_const, norm_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans le) (norm_nonneg _)) (norm_nonneg _)
  · refine ⟨h s hx.1 x (mem_closedBall_zero_iff.mpr hx.2.2), hx.2.2.trans (by tfast), fun v => ?_⟩
    rw [dirDerivWithin_id_univ, sub_self, norm_zero]
    exact mul_nonneg (by tfast) (norm_nonneg _)

end

public theorem repertoire_step [HarmCol] :
    WStep (FarApart Songs WindowSkate Sound OnAccel
      MovingLoop.TrackMatches MovingLoop.Ready JoinedLayer.Tick
        OnRT OnTip OnFold BufferedCylinder.SignalOK Tip.CmdLaw FoldingLayer.CmdLaw)
          (: Guard.Repertoire) := by
  filter_upwards
  intros
  obtain ⟨c, hc, h⟩ := Songs.songs
  refine ⟨fun s => Slot.reg_spread Rc (RegularOn.const (Event.H s)) RegularOn.id, ?_, ?_, finale,
    free_pass _ ?_, WindowSkate.minus, free_pass _ ?_⟩
  · intro s hs
    rw [h s (hs.trans Slot.onset_pos.le)]
    funext x
    rw [play, Sound.early hc (hs.trans TwoRegionControl.enter_pos.le), ceval_zero]
    rfl
  · intro s hs x hx
    rw [h s (hs.2.trans ChamberSolution.seam_onset.le)]
    exact (Slot.jet_spread_ball (port c s) (mem_closedBall_zero_iff.mp hx) le_rfl).mono
      ((Sound.playable hc).jet s).norm
  · intro s hs
    have le : Guard.sStart ≤
      TwoRegionControl.tTurn := by norm_num [Guard.sStart, TwoRegionControl.tTurn]
    exact WindowSkate.outer
      (hs.2.trans (le.trans TwoRegionControl.turn_lt_back.le)) fun m => m.1.not_ge hs.2
  · intro s hs
    rcases le_total s TwoRegionControl.tBack with h | h
    · exact WindowSkate.outer h fun m => m.2.not_ge hs.1
    rcases le_total s ChargingGeometry.entry with l | l
    · exact packing s ⟨h, l⟩
    · exact tail_light s ⟨l, hs.2⟩

end StableCascade.Guard

end

end OAI.MathematicalPhysics.NavierStokes
