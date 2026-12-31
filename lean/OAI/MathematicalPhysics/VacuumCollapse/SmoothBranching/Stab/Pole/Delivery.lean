module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPoleFinaleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.IVPoleWakes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Conclusion of the laser argument

At full power on the final arc we obtain calibrated stations with the
promised rank. In reverse we take care to reserve the passive rays;
we also record, over the whole gain disk, a stamp relative to a single
device pair.

At this point we leave the ultrafilter behind and call the ordinary
dossier assembly.
-/

set_option autoImplicit false

noncomputable section

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser Stabilization.Branching.Cal SmoothBranching.Ultra Stabilization.Branching.Ultra Filter
open Stabilization.Branching.Stab.Laser.Optics Stabilization.Branching.Stab.Laser.Optics.Booth
open Stabilization.Branching.Stab.Port.Control.Base (show0)
open scoped Topology FastInstances Weyl.Fast

variable {e : Env} [Keys]

private def endpoint (e : Env) (x : Mat e.n) : Cue e :=
  ((1, x), 0)

private theorem endpoint_mem {x : Mat e.n} (hx : x ∈ disk) :
    endpoint e x ∈ Finale.disk e := by
  have := (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num : (1:ℝ) < 2)
  simp only [Finale.disk, endpoint, mem_ball_zero_iff, Prod.norm_def]
  norm_num [this]

private theorem endpoint_continuous : Continuous (endpoint e) :=
  (continuous_const.prodMk continuous_id).prodMk continuous_const

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks]
variable [Port.Control.Base] [Booth]

private structure Receipt (e : Env) (a : Emitter e.n) (b : Receiver e.n)
    (x : Mat e.n) (r : Album e.θ) (s : Console e.θ) : Prop where
  period : s.site.p = (show0 e).site.p
  setup : s.setup = (show0 e).setup
  fabric : s.site.g = Finale.fabric e r
  device : s.cmd.device = (cmd e).device
  keys (i) : i ∈ (cmd e).device.keys → s.cmd.knobs i = r.knobs i
  latch : Latch e true s
  built : Page.Built e.θ s.tape
  shade : s.Shade e.n
  stamp : e.n ≠ 0 → Stamp e.farm s.site.shell s.toTake a b x

private def Runway (e : Env) (s : Mat e.n → Console e.θ) : Prop :=
  ∃ a b r, Finale.Tour e r ∧
    ∀ x ∈ disk, Receipt e a b x (r (endpoint e x)) (s x)

section
variable [SiteIntro] [SightAPI]

omit [Keys] in
private theorem Receipt.fitted {a b x r s} (h : Receipt e a b x r s) :
    Fitted e true s :=
  ⟨h.latch, .of_marks h.latch.deck.duet.story.posture h.latch.gain h.latch.deck.cues.marks⟩

open SmoothBranching.Cyl Stabilization.Branching.Cyl

private theorem Runway.stamped {s} (h : Runway e s) (hn : e.n ≠ 0) :
    Stamped e (show0 e).site.p s := by
  obtain ⟨a, b, r, tour, H⟩ := h
  refine {
    period := fun x hx => (H x hx).period
    setup := fun x hx => (H x hx).setup.trans (H _ (by simp [disk])).setup.symm
    fitted := fun x hx => (H x hx).fitted
    stamp := ⟨a, b, fun x hx => (H x hx).stamp hn⟩
    continuous := ?_
  }
  have echo x (hx : x ∈ disk) : Echo (show0 e).site.p (s x).site.g := by
    rw [← (H x hx).period]
    exact (H x hx).fitted.good.header.echo
  intro x hx
  have high := tour.along (endpoint e x) (endpoint_mem hx)
  have endp : Tendsto (endpoint e) (𝓝[disk] x) (𝓝 (endpoint e x)) :=
    endpoint_continuous.continuousWithinAt
  have t : TendsCOn (98 * e.θ.S / 100 : ℕ) (𝓝[disk] x)
      (fun y => (s y).site.g) (s x).site.g X := by
    intro z hz
    refine ((high z hz).reindex endp).congr ?_ (EventuallyEq.of_eq (H x hx).fabric.symm)
    exact (tendsto_fst.eventually self_mem_nhdsWithin).mono fun q hq =>
      congrFun (H _ hq).fabric.symm _
  have pos : 0 < (show0 e).site.p := by
    rw [← (H x hx).period]
    exact (H x hx).fitted.good.header.p_pos
  have cg := (cdGauge_tendsto_iff_echo pos
    ((show ∀ᶠ y in 𝓝[disk] x, y ∈ disk from self_mem_nhdsWithin).mono fun y hy =>
      ⟨(H y hy).latch.deck.cd.at_zero, echo y hy⟩)
    (H x hx).latch.deck.cd (echo x hx)).mpr t
  refine Gauge.tendsto_around_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, cg ε hε] with y hy h
  exact ⟨fun _ => congrArg₂ (· - ·) (echo y hy _) (echo x hx _), h⟩

end

variable [Album.Base] [CutD] [FixM] [Next.East] [Door] [Requested]
variable [Ray.Layout] [Laser.Plan] [Laser.Fill.Rim] [Lamp] [Spot] [Lamp.API] [Port.Control.PoolAPI]
  [Ray.Layout.Basic] [Ray.Layout.ClearanceAPI] [Iris.API]
variable [Finale.FestivalAPI] [ShutterAPI] [Ray.Layout.WakesAPI]

private theorem collect (he : Requested.valid e) (hp : Fireproof e) :
    ∃ s, Runway e s := by
  have fest := Finale.FestivalAPI.festival he
  obtain ⟨t, ht, shoot⟩ := ShutterAPI.shoot he hp
  obtain ⟨W, hw, exit⟩ := Ray.Layout.WakesAPI.run he
  obtain ⟨a, b, stamp⟩ := Ink.stamp he
  let arc := (Door.arc e).pre t
  have gather : Ev (∀ x ∈ disk, ∃ s, Receipt e a b x (arc.fn (endpoint e x)) s) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    let p : Hy (Cue e) := endpoint e x
    let j : Hy (Cue e) := t.fn p
    let q : Hy (Cue e) := (Door.tilt e).fn j
    have h₂ : Ev (‖p‖ < 2) := hx.mono fun h => mem_ball_zero_iff.mp (endpoint_mem h)
    have hj : Ev (‖j‖ < 3) := ht.lt p h₂
    have hq := (fest.map.lt j hj).mono fun h => h.trans (by norm_num : (4:ℝ) < 4.5)
    have jpot : Ev (j.1 = (1, x)) := by
      filter_upwards [ht.power, h₂] with _ eq h
      exact eq p (mem_ball_zero_iff.mpr h)
    have qpot : Ev (q.1 = (1, x)) := by
      filter_upwards [fest.map.power, hj, jpot] with _ eq h e
      exact (eq j (mem_ball_zero_iff.mpr h)).trans e
    obtain ⟨site, _, _, photos, limit, reserve⟩ := shoot p h₂ hw
    have issued := stamp q hq
      (qpot.mono fun h => congrArg Prod.fst h)
      site.shell
      (photos.mono fun ⟨_, h⟩ => h.story.mantle.i)
      (fun i _ => exit limit reserve i)
    filter_upwards [photos, fest.mount j hj, issued, jpot, qpot] with _ ph hm st ej eq
    obtain ⟨c, h⟩ := ph
    have shade := hm.2.1 (congrArg Prod.fst ej)
    rw [show q.1.2 = x from congrArg Prod.snd eq] at st
    exact ⟨Finale.console e ((Door.arc e).fn j) site c, h.p, rfl, h.g, h.device,
      fun _ hi => h.keys hi, hm.2.2 _ _ h, hm.1, shade, fun hn => st hn shade⟩
  obtain ⟨i, tour, all⟩ := ((fest.tour t ht).and gather).exists
  let : UIdx := i
  have : Nonempty (Console e.θ) :=
    let ⟨s, _⟩ := all 0 (by simp [disk])
    ⟨s⟩
  exact ⟨fun x => Classical.epsilon (Receipt e a b x (arc.fn (endpoint e x))),
    ⟨a, b, arc.fn, tour, fun x hx => Classical.epsilon_spec (all x hx)⟩⟩

public theorem deliver [SiteIntro] [SightAPI] [Stab.Stage] [Requested.API] [StoryAPI]
    [LatchAPI] [PaletteAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [StampAPI] :
    FinaleAPI where
  forward {e} he hp hf := by
    obtain ⟨s, hs⟩ := collect ((Requested.API.iff e).mpr he) hp
    obtain ⟨_, _, _, _, all⟩ := hs
    have h := all 0 (by simp [disk])
    refine ⟨s 0, h.fitted, h.fitted.bare.rendered h.built, ?_⟩
    have v := h.latch.ready
    exact (v.ancient v.frost_gamma).zero_iff.mpr
      (fun z hz => h.shade z hz (fun ne => (ne hf).elim))
  reverse {e} he hp hr := by
    obtain ⟨s, hs⟩ := collect ((Requested.API.iff e).mpr he) hp
    obtain ⟨D, valid, lit, eq⟩ := StampAPI.assemble (hs.stamped hr)
    obtain ⟨_, _, _, tour, all⟩ := hs
    refine ⟨D, (cmd e).device, s, valid, lit, fun x hx =>
      ⟨(all x hx).fitted, (eq x).symm, (all x hx).device, fun i hi => ?_⟩⟩
    exact ((tour.knobs _ (endpoint_mem hx) i).comp
      endpoint_continuous.continuousAt).continuousWithinAt.congr
      (fun y hy => (all y hy).keys i hi) ((all x hx).keys i hi)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pole.deliver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
