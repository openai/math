module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationCurrents
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationFlow

/-!
# Station transmissions

We expose features of the station solution and convergence to the generic
and working stations. As in Vp, and used for the year calculation.

* `Transmitted`: a station tuned to the request, possibly detuned.
  Stabilization success; two ways to read the marks.
* `Transmission`: motion from a bare reference to such stations.
  Includes the strong convergence conclusions for chamber solves
  and physical sites; one has priced WP estimates too.
* `TransmissionChannel`: transmissions with respect to both channels,
  in particular transmission success on tiny tickets.
* `GleamingMaster`: transmissions directly on the press.

A few key invariants:
* the reference and transmitted stations are stable;
* in the E chamber allocator outputs are muted;
* Mark kit, pin device, setups, cutoff and damping are all fixed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

section

open Cal Ultra Filter
open scoped Topology Matrix.Norms.Elementwise

variable {θ : Turf} [SiteCore] [SiteData] [Cusp.Engine] [Tracks]

structure Transmitted (e : Env) (s : Console e.θ) (q : Req) : Prop where
  duet : Duet e true s.toShow
  stereo : Stereo e s
  air : s.OnAir
  golden : s.Golden
  ready : s.Ready
  stable : s.Stable
  slip : s.cmd.slip = q.slip
  tilt : s.cmd.tilt = q.tilt
  output : ∀ i ∈ s.board, s.outputs i = q.target i
  muted : s.expansion.output s.v = 0
  k : s.k = q.h ^ (-Param.bStar)
  detune : ∀ i ∈ s.cmd.job.c.nodes, s.cmd.detune s.site.i i = 0
  row : ∀ r ∈ s.cmd.job.rows, s.cmd.row s.site.i r = 0
  scale : e.pinned = true → s.cmd.device.scale s.site.e s.P = q.pin

/-- Configuration quantities which remain fixed with respect to
the reference. -/
structure Console.Synchronized (s t : Console θ) : Prop where
  period : t.P = s.P
  scene : t.scene = s.scene
  east : t.east = s.east
  cut : t.cut = s.cut
  damp : t.damp = s.damp
  job : t.cmd.job = s.cmd.job
  kit : t.cmd.kit = s.cmd.kit
  device : t.cmd.device = s.cmd.device
  presets : ∀ i ∈ s.cmd.job.presets, t.cmd.knobs i = s.cmd.knobs i
  move : t.site.shell = s.site.shell.move t.site.g

variable [Stage] [Gear.Climate]

structure Transmission (e : Env) (s : Console e.θ) (a : Req)
    (L : Filter (Console e.θ × Req)) : Prop where
  bare : Bare e true s.toShow
  keyed : Keyed e s.site s.cmd
  tuned : s.Tuned s.cmd.rack
  baffled : s.cmd.rack.Baffled e.θ s.P s.I s.damp
  shrouded : s.cmd.rack.Shrouded s.P s.damp
  cg : L.IsCountablyGenerated
  center : pure (s, a) ≤ L
  live : ∀ᶠ x in L, Transmitted e x.1 x.2
  fixed : ∀ᶠ x in L, s.Synchronized x.1
  close {x : Hy (Console e.θ × Req)} : Near L x → s.Close x.1
  limit {x : Hy (Console e.θ × Req)} : Near L x → s.Limit x.1.toTake
  check : ∃ p C, CheckB p s.toTake C ∧ ∀ᶠ x in L, CheckB p x.1.toTake C
  strong : StrongShell e.farm L (fun x => x.1.site.shell) s.site.shell
  g : TendsCOn e.θ.display L (fun x => x.1.site.g) s.site.g Cyl.X
  program : Tendsto (fun x => x.1.site.program) L (𝓝 s.site.program)
  slots : TendsCOn ↑(e.θ.S * 9 / 10) L (fun x => x.1.slots) s.slots Set.univ
  knobs : Tendsto (fun x => x.1.cmd.knobs) L (𝓝 s.cmd.knobs)
  slip : Tendsto (fun x => x.1.cmd.slip) L (𝓝 s.cmd.slip)
  tilt : Tendsto (fun x => x.1.cmd.tilt) L (𝓝 s.cmd.tilt)

namespace Transmission

variable {e : Env} {s : Console e.θ} {a : Req} {L : Filter (Console e.θ × Req)}
  (h : Transmission e s a L)
include h

lemma base : Transmitted e s a :=
  h.live.filter_mono h.center

lemma mono {M : Filter (Console e.θ × Req)} (le : M ≤ L)
    (center : pure (s, a) ≤ M) (cg : M.IsCountablyGenerated) :
    Transmission e s a M :=
  have id : Tendsto (fun x => x) M L := tendsto_id.mono_left le
  { h with
    center
    cg
    live := h.live.filter_mono le
    fixed := h.fixed.filter_mono le
    close := fun hx => h.close (hx.trans le)
    limit := fun hx => h.limit (hx.trans le)
    check := let ⟨p, C, hc, he⟩ := h.check; ⟨p, C, hc, he.filter_mono le⟩
    strong := h.strong.reindex id
    g := fun _ hz => (h.g _ hz).reindex id
    program := h.program.mono_left le
    slots := fun _ hz => (h.slots _ hz).reindex id
    knobs := h.knobs.mono_left le
    slip := h.slip.mono_left le
    tilt := h.tilt.mono_left le }

end Transmission

structure Press.Gleaming (e : Env) (p : Press e.θ) : Prop where
  current : Transmission e p.base p.center p.currentFlow
  future : ∀ᶠ n in atTop,
    Transmission e (p.ticket n p.center) p.center (p.futureFlow n)

class GleamingMaster [CoreSeed] [Studio] : Prop where
  gleaming : Ev (Press.Gleaming labEnv press)

variable [Bench] [Scope] [Venue] [Display]

abbrev TransmissionAt (e : Env) (s : Station) (a : Req) (L : Stream) :=
  Transmission e (view s e.θ) a (L.map (viewReq e.θ))

variable [CoreSeed] [Stock] [Channel] [Program]

class TransmissionChannel : Prop where
  now : Ev (TransmissionAt labEnv generic baseReq current)
  later : Ev (TransmissionAt labEnv working baseReq future)

namespace TransmissionChannel

variable [Fork] [CoreSeedOK] [Device] [ChannelOK] [TransmissionChannel] {q : Hy Req}

lemma ticket (h : IsTiny q) :
    Ev (Transmitted labEnv (view (factory q) Param.turf) q) :=
  (ChannelOK.current_near h).ev
    (std_labEnv.map fun e (x : Station × Req) => Transmitted e (view x.1 e.θ) x.2)
    (now.mono Transmission.live)

lemma fixed_ticket [StockOK] (h : IsTiny q) :
    Ev ((view generic Param.turf).Synchronized (view (factory q) Param.turf)) :=
  (ChannelOK.current_near h).ev
    (std_labEnv.map₂ StockOK.std_generic fun e s (x : Station × Req) =>
      (view s e.θ).Synchronized (view x.1 e.θ))
    (now.mono Transmission.fixed)

end TransmissionChannel

/-! ## From the press to the channels -/

variable [Studio] [Fork] [CoreSeedOK] [Device] [Master] [ChannelOK] [ChannelMaster]
  [GleamingMaster]

theorem gleaming_channel : TransmissionChannel where
  now := by
    filter_upwards [GleamingMaster.gleaming, Master.generic, Master.center,
      ChannelMaster.current_le, ChannelOK.current_center, ChannelOK.current_cg]
      with _ hp hg hc hl ho cg
    have h := hp.current
    erw [← hg, hc] at h
    apply h.mono (M := current.map (viewReq labEnv.θ)) hl _ (by infer_instance)
    simpa only [Filter.map_pure] using! map_mono (m := viewReq Param.turf) ho
  later := by
    let statement (e : Env) (mach : ∀ θ, Press θ) (n : ℕ) : Prop :=
      let p := mach e.θ
      Transmission e (p.ticket n p.center) p.center (p.futureFlow n)
    have h := Master.vast.ev (std_labEnv.map₂ Master.std_machine statement)
      (GleamingMaster.gleaming.mono Press.Gleaming.future)
    filter_upwards [h, Master.factory, Master.center, ChannelMaster.future_le,
      ChannelOK.future_center, ChannelOK.future_cg] with _ ht hf hc hl ho cg
    dsimp only [statement] at ht
    erw [← hf, hc] at ht
    apply ht.mono (M := future.map (viewReq labEnv.θ)) hl _ (by infer_instance)
    simpa only [Filter.map_pure] using! map_mono (m := viewReq Param.turf) ho

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.gleaming_channel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
