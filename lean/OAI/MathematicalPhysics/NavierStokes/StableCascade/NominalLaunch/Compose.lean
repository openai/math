module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
import OAI.Analysis.AsymptoticField.Trajectory.Mapper
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Assembly.Playback
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active


open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace StableCascade.NominalLaunch

open Analysis.AsymptoticField StableCascade Transfer TwoRegionControl BufferedCylinder Set VJet
open scoped FastCol

/-! ## Commissioning -/

theorem commission [HarmColShift] :
    WStep (FarApart GapReady DwellReady MainReady PilotReady Program.Reference AppointmentOK
      Capacity.PortLaw Proper TwoRegionControl.CanPlay)
      (Early Fits Commission Ready Routes : Playback) := by
  filter_upwards with p
  intros
  -- Assemble the CW input.
  let q := cpowN (p.B 1000 * p.S 981 / 4)
  have stretch : q ^ 4 = cpowN (p.B 1000 * p.S 981) := by
    change cpowN _ ^ 4 = _
    rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two, pow_two, ← cpowN_add, ← cpowN_add]
    congr 1
    ring
  let early : Early := ⟨⟨Gap.pulse, Dwell.dwell, Main.pulse, Pilot.pilot, q⟩⟩
  refine ⟨early, ⟨rfl, rfl, rfl, stretch, rfl⟩, ?_⟩
  have h : Active tTurn Nominal.launch Main.pulse (TwoRegionControl.e 210) := by
    rw [Program.Reference.launch, AppointmentOK.launch]
    exact MainReady.active
  have hp : plans.Good := by
    refine ⟨GapReady.active, DwellReady.good,
      (h.widen le_rfl Proper.launch.2.le).add Proper.active, PilotReady.pilot, ?_⟩
    change Pull q
    refine ⟨cpowN_pos _, ?_⟩
    rw [stretch, norm_cpowN, Real.exp_le_exp]
    tfast
  -- Commission a rule. Suppression relative to the nominal tail
  -- follows by silence of the earlier Main program.
  obtain ⟨r, s, F, hr⟩ := CanPlay.play fits_degree Proper.shore hp
  let c : Commission := ⟨r⟩
  let rt : Routes := ⟨s, F⟩
  refine ⟨c, ⟨hr.adm.operational, ?_⟩, rt, hp, hr, ?_⟩
  · intro b a hb ha t ht x hx
    have ht' : t ∈ TwoRegionControl.swTime := ⟨Proper.launch.1.le.trans ht.1, ht.2⟩
    have agree : plans.main t = Nominal.main t := by
      change Main.pulse t + Nominal.main t = _
      rw [h.after ht.1, zero_add]
    rw [← agree]
    exact hr.performs.suppresses hb ha t ht' x hx
  · intro b a t hb ha ht
    funext x
    change command (r.respond b a) _ _ = _
    rw [command, (hr.performs.issues hb ha).gap t ht]
    exact Program.eval_enlarge two_le_degree (plans.gap t) x

/-! ## Delivery -/

theorem regularStep :
    WStep (FarApart Proper Foundation Echo Playback) (: RegularLink) := by
  filter_upwards with p
  intros
  have play (t) (before : t ≤ tBack) :
      regular t = command (Commission.rule.respond Event.wind Event.anchor) t := by
    rw [regular, regularPort_eq_response Echo.agree before]
    rfl
  have hb := Foundation.breeze
  have ha := Foundation.actuated
  refine ⟨Playback.plays.performs.issues hb ha, play, ?_⟩
  intro t ht
  rw [play t ((ht.2.trans watch.load_turn.le).trans turn_lt_back.le)]
  exact Playback.gap hb ha ht

section
open Program JoinedLayer

theorem deliveryStep [HarmCol] [HarmColShift] :
    WStep (FarApart Capacity.PortLaw Tick AppointmentOK SignalOK MainReady Fits Reference
      OnRT Caption Echo RegularLink) (: MainDelivery) := by
  filter_upwards with p
  intros
  have launch_le : Day.launch ≤ tReset := by
    rw [← AppointmentOK.launch]
    exact SignalOK.launch_lt.le.trans (sub_le_self _ gap_pos.le)
  have after {t} (ht : Day.launch ≤ t) : ideal t = Signal.total t := by
    rw [ideal, Pi.add_apply, MainReady.active.after ht, zero_add]
  have late {t} (ht : t ∈ Icc tBack tEnd) : regular t = ceval (Signal.total t) := by
    have before : t ≤ Slot.onset := ht.2.trans ((Tick.tip.trans Tick.fold).trans Tick.arch).le
    rw [SignalOK.total_eq_after (watch.reset_back.le.trans ht.1),
      regular, Echo.agree t before, ← Caption.score t]
    exact OnRT.eq Caption.control (HyperfiniteJoining.Icc_subset_stage ht)
  refine ⟨?_, after, ?_, late⟩
  · intro t ht
    exact ideal_eq_main (by rwa [AppointmentOK.launch])
  · intro t x ht hx
    -- Before end of plus: translate coefficient suppression into
    -- spatial jets. After: exact.
    rcases le_total t tBack with h | h
    · rw [ideal_eq_plans Fits.main Reference.main h, RegularLink.command _ h]
      exact Assembly.eval_main two_le_degree _ _ (RegularLink.issued.main t ⟨ht.1, h⟩) x hx
    · rw [late ⟨h, ht.2⟩, after (launch_le.trans (watch.reset_back.le.trans h)), sub_self]
      exact (JetBound.const (0 : AsymptoticVector3)).mono
        (by rw [norm_zero]; exact (Real.exp_pos _).le)

end

/-! ## Minus collar -/

open Guard

theorem minusStep :
    WStep (FarApart RegularLink SShield Guard.Shell) (: Guard.MinusCollar) := by
  filter_upwards with p
  intros
  obtain ⟨G, tether, radius⟩ := SShield.guard
  have late := ((Guard.sEnd_lt_dStart.trans Guard.dStart_lt_back).trans watch.back_one).le
  constructor
  refine Collar.of_tether (ε := Guard.toll) tether radius ?_
    (Icc_subset_Icc Guard.neg_one_lt_sStart.le (late.trans Slot.one_lt_last.le)) (by tfast)
    le_rfl (by tfast) (by tfast)
  intro t ht x hx
  have ht' := Icc_subset_Icc Guard.sStart_pos.le Guard.sEnd_lt_dStart.le ht
  have post : ‖x‖ ≤ Guard.postRad := by rw [hx]; tfast
  have vv := (Shell.first ht' post).symm.weaken (δ := Guard.toll) (by tfast)
  have inGap := Icc_subset_Icc Guard.gap_lt_sStart.le Guard.sEnd_lt_load.le ht
  unfold VGap at vv
  rw [RegularLink.gap t inGap] at vv
  exact vv

/-! ## Main collar -/

theorem mainShield [HarmCol] :
    WStep (FarApart MainVest Insignia.Ready MainDelivery Guard.Horizon Dates)
      (: Guard.MainCollar) := by
  filter_upwards with p
  intros
  obtain ⟨f, g, h, -⟩ := MainVest.vest
  let I := Icc Guard.dStart Day.park
  let u := ideal - Insignia.pulse
  have hI : I ⊆ Icc tTurn tEnd := Icc_subset_Icc Guard.turn_lt_dStart.le Dates.park_lt.le
  have one : 1 < ‖Guard.dRad‖ := by tfast
  have sub : I ⊆ Icc 0 1 :=
    hI.trans (Icc_subset_Icc (by norm_num [tTurn]) (by norm_num [tEnd]))
  -- Ideal inverse motion as tether; also controls radial drift.
  have tether : Tether g (fun t => ceval (u t))
      (Guard.ringZone I ‖bandRadius‖) (bandRate ^ 3) := by
    rw [norm_bandRadius]
    exact Tether.of_chart isOpen_univ band_open (prod_mono (subset_univ _) Subset.rfl)
      (Real.one_le_exp (p.S_pos _).le) h.back.reg
      (fun t _ _ => h.good.jet t) (fun t _ _ => h.back.jet t)
      (fun _ _ x _ => (VJet.cjet_ceval _ x).reg)
      (fun t _ => ⟨h.good.maps t, h.back.maps t, h.inverse t⟩)
      (fun t _ _ => h.ode t)
  constructor
  refine Collar.of_tether (ε := Real.exp (-8)) tether ?_ ?_
    (sub.trans (Icc_subset_Icc (by norm_num) Slot.one_lt_last.le)) one.le
    (by tfast) (by tfast) (by tfast)
  · intro t _ x hx
    have hb : x ∈ Guard.band := hx.trans norm_bandRadius
    have b := h.radial t (h.back.maps t hb)
    rw [(h.inverse t).2 hb, norm_sub_rev] at b
    exact b.trans_lt one
  · intro t ht x hx
    -- The tether tolerates perturbations. Use shell accuracy, beacon
    -- already silent, and suppression on the main ball.
    apply VGap.symm
    apply (Horizon.uncoupled (sub ht) (by rw [hx]; tfast) (by rw [hx]; tfast)).trans
    apply VGap.weaken _ (show Guard.micro 1030 ≤ _ by tfast)
    have he : u t = ideal t := by
      exact sub_eq_self.mpr (Insignia.Ready.active.after
        (le_trans (by norm_num [Guard.dStart]) ht.1))
    have j := MainDelivery.early (x := x) (hI ht) (by rw [hx]; tfast)
    rw [um_box_eq, ← he] at j
    exact .of_jetNorm_sub j (cjet_ceval _ _).reg.diff (by tfast) le_rfl (by tfast)

end StableCascade.NominalLaunch

end

end OAI.MathematicalPhysics.NavierStokes
