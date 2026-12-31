module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.VelocityExpansionAndSteps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Program.RegularCommand
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Exposure
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapBeam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Trajectory.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastCol

/-! ## Dry column construction -/

namespace Bore
open scoped FastPack
open ElasticDrive

section
open Program VJet

wvariable Tunes JoinedLayer.Boxes Sound

/-- Through nonpositive receiving times after the ramp, the nominal goal is quiet. -/
theorem dry_quiet [HarmCol] : Icc (-1) 0 ⊆ quiet Demand.target := by
  intro s hs l
  have tm : s ∈ slow := Guard.slow_life ⟨hs.1, hs.2.trans Slot.last_pos.le⟩
  have box := JoinedLayer.Boxes.control.zero
  have obs : observe degree (ceval (d := degree) 0) 0 l = 0 := by
    rw [observe, show ceval (d := degree) 0 = fun _ => 0 from funext (ceval_zero _)]
    rw [cds_zero]
    rfl
  have read := Tunes.read box l (emissionTimescale * s) tm
  rw [Tunes.tweak_zero, add_zero, mul_div_cancel_left₀ _ (cpowN_pos _).ne',
    Sound.early box (hs.2.trans TwoRegionControl.enter_pos.le), obs, mul_zero] at read
  rw [read, mul_zero, norm_zero]
  exact (Real.exp_pos _).le

end

public theorem dry_law [HarmCol] :
    WStep (FarApart Cap.Engraved Cap.PlateMatch PlatformLaw PhysicalExtension.Laws
        Rectification.GuardLaw Program.Tunes JoinedLayer.Boxes Program.Sound)
      (DryFlow DryFormula : DryLaw) := by
  filter_upwards
  intros
  let inst : DryFlow := ⟨raw (ExteriorPotential.cvt .inner origin.iY origin.iF), translation⟩
  refine ⟨inst, ⟨rfl⟩, ⟨?_⟩⟩
  have h := transit Rectification.GuardLaw.spectrum
  exact { h with calm := fun {p} hp hm ht => h.calm hp hm (dry_quiet ht) }

public theorem dry_local :
    WStep (PlatformLaw DryFormula Rectification.GuardLaw) (: DryLocal) := by
  filter_upwards
  intros
  constructor
  · rw [DryFormula.eq]
    exact PlatformLaw.raw_harm
  · rw [DryFormula.eq]
    exact PlatformLaw.raw_jet Rectification.GuardLaw.spectrum.size

end Bore

namespace Guard
open Bore Transfer

/-! ## From plates to column estimates -/

section
wvariable PlateApprox DryLocal

theorem dock {s x} (hs : s ∈ life) (hx : x ∈ arena) :
    DifferentiableAt 𝓡 (plate s) x ∧ VGap plate column dust s x := by
  have dc : RegularAt (column s) x :=
    (RegularAt.const Rc).smul
      ((DryLocal.jet (arena_region hs hx)).reg.comp ((RegularAt.const Rc⁻¹).smul RegularAt.id))
  have j := PlateApprox.jet s hs x hx
  constructor
  · exact (sub_add_cancel (plate s) (column s)) ▸ (j.reg.add dc).diff
  · exact VGap.of_jetNorm_sub j dc.diff (Real.exp_pos _) (by tfast) (by tfast)

end

section
open ChamberSolution JoinedLayer
wvariable Exposure Recorded PromptSet FromArchive AnnalsLaw BeamLaw Slot.Stress

/-- Off film, absorb leading field into plate error budget. -/
theorem mist [NearlyInternal.ColKernelTheory] {s x} (hs : s ∈ accelTime)
    (hx : x ∉ Film.atTime s) (dp : DifferentiableAt 𝓡 (plate s) x) :
    VGap (plate + baseBody) plate dust s x := by
  have f : s ∈ first := ⟨.inl hs.1, hs.2.trans_lt seam_onset⟩
  have hz := ChamberSolution.zero_mem_disk
  have e : baseBody s = (Annals.layer Final.prompt).b (s, 0) := by
    rw [baseBody, Recorded.body, (FromArchive.shows.agrees (first_hours f)).base]
    rfl
  rw [Exposure.early s hs] at hx
  have m := BeamLaw.mild PromptSet.ok (s, 0) ⟨f, hz⟩ x hx
  apply VGap.weaken _ (show scalePowerNorm (-0.99) ≤ dust by tfast)
  refine VGap.of_split ((add_comm _ _).trans (congrArg (· + _) e)) ?_ dp m.1 m.2
  have r : Regular ((Annals.layer Final.prompt).b (s, 0)) :=
    (AnnalsLaw.historic PromptSet.ok).toEvolving.reg_b.comp
      (f := fun y => ((s, 0), y)) ((RegularOn.const _).prod RegularOn.id)
      (fun _ _ => ⟨⟨first_hours f, hz⟩, trivial⟩)
  exact (r.regAt Filter.univ_mem).diff

end

open ChamberSolution JoinedLayer in
public theorem plaza_step [NearlyInternal.ColKernelTheory] :
    WStep (FarApart PlateApprox Shell DryLocal Parking
        Exposure Recorded PromptSet FromArchive AnnalsLaw BeamLaw) (: Plaza) := by
  filter_upwards
  intros
  constructor
  · intro s x hs hx h
    refine VGap.trans ((Shell.bare hs hx ?_).weaken (by tfast)) (dock hs hx).2
    exact h.imp_right (lt_of_lt_of_le (by tfast))
  intro s x hs hx h
  have t := accelLife hs
  have m : s ∈ Icc BufferedCylinder.Day.park 1 :=
    ⟨Parking.time.2.trans hs.1, hs.2.trans (sub_le_self _ Slot.t0_pos.le)⟩
  obtain ⟨dp, gap⟩ := dock t hx
  exact ((Shell.vacuum m hx).weaken (by tfast)).trans ((mist hs h dp).trans gap)

/-! ## Driving the shell -/

open Keel

theorem dust_le [Params] [FarApart] : toll ≤ dust := by tfast

section
wvariable FarApart Keel ColumnLaw

theorem zone {I J : Set 𝓡} {r : ℝ} (h : Glide regular J r)
    (hr : r = 0 ∨ 1 ≤ r) (part : I ⊆ driveTime) (sub : I ⊆ J) {z : 𝓡 → AsymptoticVector3 → Prop}
    (allow : ∀ t ∈ I, t ∈ life → ∀ x, z t x →
      VGap v column dust t x ∧ x ∈ arena ∧ r ≤ ‖x‖) :
    LogZone v I z toll (logCost 166) := by
  intro a b hab i q hq hz
  have ok := fun t ht => allow t (i ht) (driveLife (part (i ht))) _ (hz t ht)
  exact ColumnLaw.log h hr hab (i.trans (subset_inter part sub))
    ((hq.weaken dust_le).vgap fun t ht => (ok t ht).1) fun t ht => (ok t ht).2

end

public theorem earlyLog_step :
    WStep (FarApart Parking Plaza ColumnLaw Repertoire) (: EarlyLog) := by
  filter_upwards
  intros
  have ds_pos := neg_one_lt_sStart.le
  have spanDates := sStart_lt_sEnd.le
  have landDates := sEnd_lt_dStart.le
  have end_late := landDates.trans (entryDates.trans accelDates)
  have end_early := ds_pos.trans spanDates
  constructor
  · refine zone Repertoire.before (.inl rfl)
      (Icc_subset_Icc le_rfl (spanDates.trans end_late)) (Subset.refl _) ?_
    exact fun _ ht m _ hx =>
      ⟨Plaza.bare m hx (.inl (ht.2.trans (spanDates.trans landDates))), hx, norm_nonneg _⟩
  · refine zone Repertoire.minus (.inr (by tfast))
      (Icc_subset_Icc ds_pos end_late) (Subset.refl _) ?_
    exact fun _ ht m _ hx => ⟨Plaza.bare m hx.1 (.inl (ht.2.trans landDates)), hx⟩
  · refine zone Repertoire.after (.inl rfl)
      (Icc_subset_Icc end_early (entryDates.trans accelDates))
      (Icc_subset_Icc le_rfl (entryDates.trans accelDates)) ?_
    exact fun _ ht m _ hx => ⟨Plaza.bare m hx (.inl ht.2), hx, norm_nonneg _⟩
  · have last := Parking.time.2.trans accelDates
    refine zone Repertoire.after (.inl rfl) (Icc_subset_Icc (end_early.trans landDates) last)
      (Icc_subset_Icc landDates last) ?_
    exact fun _ _ m _ hx => ⟨Plaza.bare m hx.1 (.inr hx.2), hx.1, norm_nonneg _⟩
  · have le : sEnd ≤ TwoRegionControl.tTurn := by norm_num [sEnd, TwoRegionControl.tTurn]
    have start := (le.trans TwoRegionControl.turn_lt_back.le).trans Parking.time.1
    have w : ‖dRad‖ ≤ workRad := by tfast
    refine zone Repertoire.after (.inl rfl) (Icc_subset_Icc (end_early.trans start) accelDates)
      (Icc_subset_Icc start accelDates) ?_
    exact fun _ _ m _ hx =>
      ⟨Plaza.bare m hx.1 (.inr (w.trans hx.2.le)), hx.1, norm_nonneg _⟩

public theorem accelerate_step :
    WStep (FarApart Plaza ColumnLaw Repertoire) (: Accelerate) := by
  filter_upwards
  intros
  constructor
  · refine zone Repertoire.after (.inl rfl) accelDrive
      (Icc_subset_Icc (sEnd_lt_dStart.le.trans entryDates) le_rfl) ?_
    exact fun _ ht _ _ hx => ⟨Plaza.vacuum ht hx.1 hx.2, hx.1, norm_nonneg _⟩
  intro x hx clear cone
  have gap := fun t ht => Plaza.vacuum ht (clear t ht).1 (clear t ht).2
  obtain ⟨size, calm⟩ := ColumnLaw.capture x ((hx.weaken dust_le).vgap gap) cone
  exact ⟨size, (calm.vgap (fun t ht => (gap t ht).symm)).weaken dust_le le_rfl⟩

end Guard
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
