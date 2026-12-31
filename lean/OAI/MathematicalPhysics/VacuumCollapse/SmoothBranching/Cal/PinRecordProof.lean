module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.PinRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.AnnualOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr

/-!
# The calibrated tickets set the pin scale

Here we take the exact pin shot scale on the transmitted stations,
and transfer to the issuance sequence by locality. Cf. Ib1.1 with
Xa1.3 (shooting replacement); see also Ao1.2–Ao1.5, Ai2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

section
open Stab Pin Merger World Filter Set Ultra
open BaseStation (P)
open Stab.Venue (site)

variable [SiteCore] [SiteData] [HeaderWorld] [CongrAPI]
variable [Bench] [Scope] [Venue] [Display] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]

lemma pins [BaseStation] [Issue] [BiGauge] [ECore] [PinChoice] [Era] [EngineConfig]
    {e : Env} {c : Bool}
    {s : Station} {a : Req} {L : Stream} {g : ℕ → Station × Req}
    (T : TransmissionAt e s a L) (f : SurfaceAt e s L) (t : Tendsto g atTop L)
    (r : ∀ᶠ n in atTop, (g n).2.pin = Era.cal.detune EngineConfig.script n)
    (h : Stamp c e (site s).shell (Scope.scene s).setup (Scope.east s)
      (fun n => Scope.u (g n).1) (fun n => Scope.v (g n).1)) :
    Pins := by
  let w := view s e.θ
  obtain ⟨z,hz,hz',_,src⟩ := h.pin
  have p : P = w.site.P := by rw [h.base]; rfl
  have hhh := f.center.header
  have zone := hhh.farm.pinZone
  have shell : cage e.K ⊆ Geometry.shell 0.114 0.202 := by
    intro x hx
    exact Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) (zone.sub hx)
  refine ⟨z, w.cmd.device, ?_, by rw [h.cage]; exact hz', src, ?_, ?_⟩
  · have : BaseOK := by
      rw [h.base]; exact Cyl.station_ok hhh.p_pos hhh.echo
    rw [h.cage]
    exact ⟨BaseOK.P_pos, funext BaseOK.period_e, zone.compact,
      fun x hx => h.setup.regular x (shell hx)⟩
  · rw [p] at hz
    rw [h.cage, p, ← hz.uniq _ (T.keyed.tangent h.pinned).toTrapped]
    apply (T.keyed.centered h.pinned).congr
    rw [h.base]
    exact fun _ hx => (Cyl.extendE_eq _ (shell (interior_subset hx))).symm
  · have t' : Tendsto (viewReq e.θ ∘ g) atTop _ := tendsto_map.comp t
    filter_upwards [r, t'.eventually T.live, t'.eventually T.fixed, t.eventually f.eventually]
      with n hn live lock sur
    let u := view (g n).1 e.θ
    have d : u.cmd.device = w.cmd.device := lock.device
    have pc : u.P = P :=
      lock.period.trans ((p.trans f.center.period).symm)
    have pu : u.site.P = u.P := sur.period
    rw [← hn, ← d, ← pc]
    refine Eq.trans ?_ (live.scale h.pinned)
    change _ = u.cmd.device.scale u.site.e u.P
    rw [← pu]
    refine ((live.stereo.armed_actual h.pinned).scale_eq ?_).symm
    intro x hx
    have hx' := zone.sub (interior_subset hx)
    exact (sur.e _ (Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) hx')).trans
      (h.issueE _ _ (Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) hx')).symm

open Code CPU Param

public theorem pin_record [Built] [Device] [Running] [Program] [Fork] [CoreSeed] [CoreSeedOK]
    [DeviceOK] [ProgramOK] [Stock] [StockOK] [Annual] [AnnualOK]
    [Channel] [ChannelOK] [TransmissionChannel] [SurfaceChannel] [ELog] [ESeal] :
    PinRecord where
  ev := by
    have r : Ev (∀ n : ℕ, Y ≤ cal.yearOfCycle n →
        (actual (cal.label n)).req.pin = cal.detune Program.script n) := by
      rw [ev_forall]
      intro n
      rw [ev_imp]
      intro hn
      let : Scale := ⟨cal.h (cal.yearOfCycle n)⟩
      exact AnnualOK.pin (AliveCycle.plate (late_Y.mono hn).alive)
    filter_upwards [r, CoreSeed.adapt_turf, AnnualOK.future_nat, SurfaceChannel.later,
      TransmissionChannel.later, ESeal.ev] with i h he t f T stamp
    rw [← he] at stamp
    let : BiGauge := ELog.gauge
    let : BaseStation := ELog.base
    let : Issue := ELog.issue
    let : PinChoice := ELog.pin
    let : ECore := ELog.core
    let : Era := era
    let : EngineConfig := config
    refine pins T f t ?_ stamp
    exact ((cal.tendsto_yearOfCycle.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)).mono h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.pin_record

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
