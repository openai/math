module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbExecSlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Exec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reading
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Executing marks

On trial station data, in addition to computing at value level by tracing
rays and applying clock procedures, one needs to take derivatives (e.g.,
high-degree row measurements). In our setting for this it suffices to have
regularity in a halo. We arrange to apply the stability of execution
(`MarkAPI`) via a filter capturing the convergence of all the input data
on one workload row.

Then calculate data associated to the recurrent ray (source, frames,
normalized optical coordinate), invoking `RedExecAPI`, `ExecRayAPI`
and Spin. Access solution fields on the needed reading patches:
clocks, phases, gate charts etc. Then read all rows (high derivatives
by finite differences). This applies at either precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkExec

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Filter Set Topology Matrix Code
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl)
open Ultra.Budget (level)

open scoped FilterAll Ultra.Grow
open Mark
set_option genSizeOf false
set_option genInjectivity false

/-! ## Halo regularity

Helpers for the first stage: the workload halo and the actual
stability guarantee used. -/

@[expose] public section Halo

structure Setup where
  j : Job
  k : MarkKit
  U : Set (V 4)
  g₀ : Met
  z₀ : Knob → ℝ

structure Input where
  g : Met
  z : Knob → ℝ
  u : Node → ℝ
  tilt : TiltKey → ℝ

namespace Setup

def base (s : Setup) : Input := ⟨s.g₀, s.z₀, 0, 0⟩

abbrev src (s : Setup) (x : Input) := s.k.source s.j x.g

abbrev samp (s : Setup) (x : Input) := s.k.sample s.j x.g x.z x.u

abbrev margin (s : Setup) := s.j.loss + s.j.depth

end Setup

structure Run [Skill] [Session] (p : Precision) (W : Work) (s : Hy Setup)
    (x : Var Input) : Prop extends
    MarkKit.Request p W s.j s.k s.U s.g₀ s.z₀ x.g x.z x.u where
  tiny {w : Hy TiltKey} (hw : Ev (w ∈ s.j.tilts)) :
    ∀ [Point], Active W → x.tilt w ≺[level YY] 1

structure Trace (s : Setup) (l : Filter Input) : Prop where
  top : s.j.tier = .top
  works : s.k.Works s.j s.j.loss
  accepts : s.k.Accepts s.j s.U s.g₀ s.z₀ 0
  echoes : Function.Periodic (fun x => x ∈ interior s.U) (tx s.j.P 0)
  metric : TendsMetric s.j (3 * s.j.loss) (interior s.U) l Input.g s.g₀
  knobs : TendsKnobs s.j l Input.z s.z₀
  slip : TendsSlip s.j l Input.u 0
  tilts (w) (hw : w ∈ s.j.tilts) : Tendsto (fun x => x.tilt w) l (𝓝 0)

namespace Trace

variable {s : Setup} {l : Filter Input} (h : Trace s l)

include h

theorem tilt_plot (m) :
    TendsTiltsAt s.j m l (fun x _ => x.tilt) (fun _ => 0) (0 : ℝ) :=
  fun _ hw => tendsCAt_const (h.tilts _ hw)

variable [MarkAPI]

theorem execution :
    MarkKit.Execution s.k s.j s.j.loss s.U l
      (fun x _ => x.g) (fun _ => s.g₀) (fun x _ => x.z) (fun _ => s.z₀)
      Input.u 0 (0 : ℝ) :=
  MarkAPI.execute_dummy h.works h.accepts (h.metric.of_le (by omega)) h.knobs h.slip

theorem samples :
    TendsSampleAt s.j s.margin l
      (fun x _ => s.samp x) (fun _ => s.samp s.base) (0 : ℝ) :=
  h.execution.sample_more (h.knobs.dummy _ _)

theorem eventually_accepts :
    ∀ᶠ x in l, s.k.Accepts s.j s.U x.g x.z x.u :=
  MarkAPI.eventually_accepts h.works h.accepts (h.metric.of_le (by omega)) h.knobs h.slip

theorem scale_pos (b) (hb : b ∈ s.j.c.gates) : 0 < (s.samp s.base).scale b :=
  (h.execution.regular.self_of_nhds.tetrad _ hb).scale

theorem readings [ReadingAPI] :
    TendsReadingsAt s.j s.margin l
      (fun x _ => s.samp x) (fun _ => s.samp s.base) (0 : ℝ) :=
  ReadingAPI.tends h.samples h.works.job (fun b hb => (h.scale_pos b hb).ne')

end Trace

/-! ## Conditional law -/

private theorem law_tends {x : Hy Input} {α : Type} {f : Hy (Input → α)} {l : Hy (Filter α)}
    (hf : Std YY f) (hy : InHalo YY l (f x)) :
    Ev (Tendsto f (distAt YY x) l) := by
  change Ev (∀ s : Set α, s ∈ l → f ⁻¹' s ∈ distAt YY x)
  rw [Std.ev_forall (k := YY)]
  · intro s hs
    rw [ev_imp, mem_distAt (by ustd [hf, hs])]
    exact hy.near s hs
  · ustd [hf, hy.std, std_distAt (x := x)]

private theorem tends_met {s : Setup} {m : Filter Met} (l : Filter Input)
    (hb : s.k.Accepts s.j s.U s.g₀ s.z₀ 0)
    (hm : MetLimit (3 * s.j.loss) s.g₀ (interior s.U) m id) (hg : Tendsto Input.g l m)
    (hp : ∀ᶠ x in l, Function.Periodic x.g (tx s.j.P 0)) :
    TendsMetric s.j (3 * s.j.loss) (interior s.U) l Input.g s.g₀ where
  tends y hy := (hm.metric y hy).reindex hg
  base y hy := by
    have h := s.j.loss_bound
    exact ⟨(hm.metric y hy).contDiffAt.of_le (by exact_mod_cast (by omega : 2 ≤ 3 * s.j.loss)),
      mem_of_superset (isOpen_interior.mem_nhds hy) (hm.sliced ·)⟩
  sliced y hy := (hg.prodMap tendsto_id).eventually (hm.eventually_sliced y hy)
  periodic := hb.periodic
  eventuallyPeriodic := hp

namespace Run

variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
    (R : Run p W s x)

include R

theorem std : Std YY s := by
  change Std YY (Setup.mk s.j s.k s.U s.g₀ s.z₀)
  exact ((((R.ref.job.map Setup.mk).app R.ref.kit).app R.ref.region).app R.ref.metric).app R.ref.knobs

theorem index {α : Type} (I : Job → Finset α) {i : Hy α} (hi : Ev (i ∈ I s.j)) : Std YY i :=
  (R.ref.job.map (fun j => (I j : Set α))).of_mem_finite (.of_forall (Finset.finite_toSet _)) hi

section
variable [Point] (a : Active W)

include a

theorem pos {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) : Ev (0 < x.u n) := by
  exact (R.close a).width hn |>.mono fun h =>
    pos_of_mul_pos_right (one_pos.trans_le h) (by positivity)

theorem slip_near {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    NearStd YY 0 (x.u n) := by
  refine ⟨.const _, (nearAt_real_iff (.const _)).mpr ?_⟩
  simp only [sub_zero]
  exact (R.close a).slip hn

theorem trace : Ev (Trace s (distAt YY x)) := by
  have hm : Ev (TendsMetric s.j (3 * s.j.loss) (interior s.U)
      (distAt YY x) Input.g s.g₀) := by
    obtain ⟨l, hx, hl⟩ := (R.close a).scenery.limit
    have ht := law_tends (x := x) (.const Input.g) hx
    have hp := (mem_distAt (x := x)
      (R.std.map (fun s => {y : Input | Function.Periodic y.g (tx s.j.P 0)}))).mpr (R.close a).periodic
    exact filter_all _ => tends_met _ ¡(R.ref.accepts) ¡hl ¡ht ¡hp
  have hz : Ev (TendsKnobs s.j (distAt YY x) Input.z s.z₀) := by
    unfold TendsKnobs
    exact ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      law_tends ((R.index Job.keys hw).map (fun w x => Input.z x w)) ((R.close a).knobs hw).halo
  have hu : Ev (TendsSlip s.j (distAt YY x) Input.u 0) := by
    unfold TendsSlip
    refine ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    have ns := R.index (fun j => j.c.nodes) hn
    refine Ev.and ?_ ?_
    · exact law_tends (ns.map fun n x => Input.u x n) (R.slip_near a hn).halo
    · exact (mem_distAt (x := x) (ns.map (fun n => {y : Input | 0 ≤ y.u n}))).mpr
        ((R.pos a hn).mono fun h => h.le)
  have ht : Ev (∀ w ∈ s.j.tilts, Tendsto (fun y => Input.tilt y w)
      (distAt YY x) (𝓝 0)) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
    have h : NearStd YY 0 (x.tilt w) := by
      refine ⟨.const _, (nearAt_real_iff (.const _)).mpr ?_⟩
      simpa only [sub_zero] using R.tiny hw a
    exact law_tends ((R.index Job.tilts hw).map (fun w x => Input.tilt x w)) h.halo
  exact filter_all _ => ⟨¡(R.ref.top), ¡(R.ref.works), ¡(R.ref.accepts), ¡(R.ref.echoes),
    ¡hm, ¡hz, ¡hu, ¡ht⟩

theorem near {α : Type} [TopologicalSpace α]
    {f : Hy (Input → α)} (hf : Std YY f)
    (ht : Ev (∀ l : Filter Input, Trace s l → Tendsto f l (𝓝 (f s.base)))) :
    NearStd YY (f s.base) (f x) :=
  (inHalo_distAt YY x).lim hf (hf.app (R.std.map Setup.base))
    (filter_all _ => (¡ht) _ ¡(R.trace a))

theorem nearJet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (Input → E → F)} (hf : Std YY f)
    {z₀ z : Hy E} (hz : NearStd YY z₀ z) {m : Hy ℕ} (hm : Std YY m)
    (ht : Ev (∀ l : Filter Input, Trace s l → TendsCAt m l f (f s.base) z₀)) :
    NearStdJet YY m (f s.base) z₀ (f x) z :=
  (inHalo_distAt YY x).nearJet hm hf (hf.app (R.std.map Setup.base)) hz
    (filter_all _ => (¡ht) _ ¡(R.trace a))

theorem accepts [MarkAPI] :
    Ev (s.k.Accepts s.j s.U x.g x.z x.u) :=
  (inHalo_distAt YY x).ev (R.std.map
    (fun s y => s.k.Accepts s.j s.U (Input.g y) y.z y.u))
    ((R.trace a).mono fun h => h.eventually_accepts)

variable [MarkAPI]

theorem src_near : NearStd YY (s.src s.base) (s.src x) :=
  R.near a (R.std.map Setup.src)
    (.of_forall fun _ h => h.execution.source.tendsto_apply tendsto_const_nhds)

theorem gate_near {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    NearStd YY ((s.samp s.base).gate b) ((s.samp x).gate b) :=
  R.near a (R.std.map₂ (R.index (fun j => j.c.gates) hb) fun s b x => (s.samp x).gate b)
    (filter_all _ => fun _ h => (h.samples.gate _ ¡hb).tendsto_apply tendsto_const_nhds)

theorem scale_near {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    NearStd YY ((s.samp s.base).scale b) ((s.samp x).scale b) :=
  R.near a (R.std.map₂ (R.index (fun j => j.c.gates) hb) fun s b x => (s.samp x).scale b)
    (filter_all _ => fun _ h => (h.samples.scale _ ¡hb).tendsto_apply tendsto_const_nhds)

variable [ReadingAPI]

theorem event_near {w : Hy Cord} (hw : Ev (w ∈ s.j.c.cords)) :
    NearStd YY ((s.samp s.base).event w) ((s.samp x).event w) :=
  R.near a (R.std.map₂ (R.index (fun j => j.c.cords) hw) fun s w x => (s.samp x).event w)
    (filter_all _ => fun _ h => (h.readings.event _ ¡hw).tendsto_apply tendsto_const_nhds)

theorem chart_near {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates))
    {z : Hy (V 4)} (hz : NearStd YY 0 z) :
    NearStdJet YY s.margin ((s.samp s.base).chart s.j.d b) 0 ((s.samp x).chart s.j.d b) z :=
  R.nearJet a
    (R.std.map₂ (R.index (fun j => j.c.gates) hb) fun s b x => (s.samp x).chart s.j.d b)
    hz (R.std.map Setup.margin)
    (filter_all _ => fun _ h => (tendsCAt_fixed.prodMk tendsCAt_id).andThen (h.readings.chart _ ¡hb))

end

end Run

end Halo

/-! ## Red flight -/

theorem loss {j : Job} (h : j.tier = .top) : j.a + 100 ≤ j.loss := by
  rw [Job.loss, ite_eq_left h]
  omega

theorem present [Frame.ReadingAPI] {s : Setup} {y : Input}
    (h : s.k.Accepts s.j s.U y.g y.z y.u) :
    Frame.Present s.j.a s.j.P y.g (s.src y) := by
  obtain ⟨_, hr⟩ := h.valid.red
  exact hr.facts.present

theorem in_region [Frame.ReadingAPI] {s : Setup}
    (h : s.k.Accepts s.j s.U s.g₀ s.z₀ 0)
    (echo : Function.Periodic (fun x => x ∈ interior s.U) (tx s.j.P 0))
    (t : ℝ) : Frame.point s.g₀ (s.src s.base) t ∈ interior s.U := by
  have hr := present (s := s) (y := s.base) h
  change Frame.Present _ _ s.g₀ _ at hr
  have hp : Function.Periodic
    (fun t => Frame.point s.g₀ (s.src s.base) t ∈ interior s.U) s.j.P := by
    intro u
    simpa only [Frame.point, hr.facts.echo, rescale, ← tx_add, add_zero] using
      echo (Frame.point s.g₀ (s.src s.base) u)
  obtain ⟨u, hu, hut⟩ := hp.exists_mem_Ico₀ hr.pos t
  rw [hut]
  exact h.safe.through.mem u (Icc_subset_uIcc (Ico_subset_Icc_self hu))

namespace Trace
variable [MarkAPI] [Frame.ReadingAPI] {s : Setup} {l : Filter Input} (h : Trace s l)

include h

theorem follows :
    Follows s.j s.j.loss l (fun x _ => x.g) (fun _ => s.g₀)
      (fun x _ => s.src x) (fun _ => s.src s.base) (0 : ℝ) := by
  have := loss h.top
  apply follows_dummy (by omega) (present (s := s) (y := s.base) h.accepts)
  · exact (h.metric.of_le (by omega)).mono
      (image_subset_iff.mpr fun t _ => in_region h.accepts h.echoes t)
  · exact h.execution.source.tendsto_apply tendsto_const_nhds
  · exact h.eventually_accepts.mono fun y hy => (present (s := s) (y := y) hy).toFixed

variable [Frame.ZoomAPI]

theorem optical {b} (hb : b ∈ s.j.c.writes) :
    TendsCAt (2 : ℕ) l (fun x => redOptical s.j x.g (s.src x))
      (redOptical s.j s.g₀ (s.src s.base)) ((s.samp s.base).gate b) := by
  have := loss h.top
  have hg : (s.samp s.base).gate b =
      Frame.point s.g₀ (s.src s.base) (s.z₀ (.gateTime b)) :=
    gateAt_write (s.j.c.mem_writes.mp hb).2 _ _ _
  rw [hg]
  exact (tendsCAt_fixed.prodMk tendsCAt_id).andThen
    (h.follows.tends_redOptical (by omega) (by omega) _)

theorem den {b} (hb : b ∈ s.j.c.writes) :
    Tendsto (fun x => writeDen s.j x.g x.z (s.src x) b) l
      (𝓝 (writeDen s.j s.g₀ s.z₀ (s.src s.base) b)) := by
  have := loss h.top
  obtain ⟨bg, bk⟩ := s.j.c.mem_writes.mp hb
  have hd := h.follows.tends_writeDen (k := 0)
    (z := fun x _ => x.z) (z₀ := fun _ => s.z₀) (by omega) bk
    (tendsCAt_const (h.knobs _ (ak_gateTime bg)))
    (tendsCAt_const (tendsto_pi_nhds.mpr fun i => h.knobs _ (ak_frame bg i 0)))
  exact hd.tendsto_apply tendsto_const_nhds

theorem den_pos {b} (hb : b ∈ s.j.c.writes) :
    0 < writeDen s.j s.g₀ s.z₀ (s.src s.base) b := by
  have := loss h.top
  exact (writePhase_facts h.follows.present
    ((h.follows.facts (by omega)).rayReg.self_of_nhds.mono
      (Nat.cast_le.mpr (by omega)))
    (s.j.c.mem_writes.mp hb).2 (h.accepts.valid.frames.write _ hb)).den_pos

end Trace

theorem ref_through [Frame.ReadingAPI] {s : Setup}
    (h : s.k.Accepts s.j s.U s.g₀ s.z₀ 0)
    (he : Function.Periodic (fun x => x ∈ interior s.U) (tx s.j.P 0))
    (t) : Through s.g₀ (interior s.U) 0 (s.src s.base) t :=
  ⟨(present (s := s) (y := s.base) h).facts.lives _, fun u _ => in_region h he u⟩

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)

include R
local notation "Cc" => Comp (plan p) W

theorem mono {W' : Work} (r : W' ⊒[model] W) : Run p W' s x :=
  ⟨R.toRequest.mono r, fun h _ a => R.tiny h (a.up r)⟩

theorem met {z₀ : Hy (V 4)} {z : Var (V 4)}
    (h₀ : Ev (z₀ ∈ interior s.U)) (c : Cc z)
    (h : ∀ [Point], Active W → NearStd YY z₀ z) : Cc (x.g z) :=
  R.metric .rfl z c fun a => ⟨(R.close a).scenery.mem h₀ (h a), (h a).bound_norm⟩

theorem ref_through_ev [Frame.ReadingAPI] (t : Hy ℝ) :
    Ev (Through s.g₀ (interior s.U) 0 (s.src s.base) t) :=
  filter_all _ => ref_through ¡(R.ref.accepts) ¡(R.ref.echoes) _

variable [MarkAPI] [Frame.ReadingAPI]

theorem alignment [Frame.RedExecAPI] :
    Frame.RedAccess p W s.j.a s.j.P s.g₀ (s.src s.base) x.g (s.src x) :=
  Frame.RedRequest.compute (U := interior s.U)
   { degree := R.ref.a
     period₀ := R.std.map fun s => s.j.P
     metric₀ := R.ref.metric
     region := R.ref.region.map interior
     phase₀ := R.std.map fun s => s.src s.base
     present := R.ref.accepts.mono fun h => present (s := s) (y := s.base) h
     through := R.ref_through_ev _
     scenery := fun a => (R.close a).scenery.of_le
       (.of_forall (by omega)) (R.ref.top.mono fun h => by have := loss h; omega)
     periodic := .of fun a => (R.close a).periodic
     fixed := .of fun a => (R.accepts a).mono fun h => (present (s := s) (y := x) h).toFixed
     close := fun a => R.src_near a
     period := R.period
     metric := R.metric }

variable [ShortRayAPI]

section
variable [Point] (a : Active W)

include a

theorem down {t₀ t : Hy ℝ} (ht : NearStd YY t₀ t) :
    FlightClose (3 * s.j.loss) s.g₀ (interior s.U) 0 (s.src s.base) t₀ x.g 0 (s.src x) t :=
  (R.close a).scenery.flight (R.ref_through_ev _) (.const _) (R.src_near a) ht

theorem ray_near {t₀ t : Hy ℝ} (ht : NearStd YY t₀ t) :
    NearStd YY (ray s.g₀ 0 (s.src s.base) t₀) (ray x.g 0 (s.src x) t) :=
  (R.down a ht).endpoint.value

theorem point_near {t₀ t : Hy ℝ} (ht : NearStd YY t₀ t) :
    NearStd YY (Frame.point s.g₀ (s.src s.base) t₀) (Frame.point x.g (s.src x) t) :=
  (ht.prod (R.ray_near a ht).fst).map_const (txCLE 3).continuous

theorem across {t₀ t r₀ r : Hy ℝ} (ht : NearStd YY t₀ t) (hr : NearStd YY r₀ r) :
    FlightClose (3 * s.j.loss) s.g₀ (interior s.U) r₀ (ray s.g₀ 0 (s.src s.base) r₀) t₀
      x.g r (ray x.g 0 (s.src x) r) t :=
  (R.close a).scenery.flight
    (filter_all _ => (¡(R.ref_through_ev r₀)).changeStart ¡(R.ref_through_ev t₀))
    hr (R.ray_near a hr) ht

end

variable [ExecRayAPI] [Frame.RedExecAPI]

theorem ray_comp {t₀ : Hy ℝ} {t : Var ℝ} (c : Cc t)
    (ht : ∀ [Point], Active W → NearStd YY t₀ t) :
    Cc (ray x.g 0 (s.src x) t) :=
  (ExecFlight.of_region R.metric .zero R.alignment.phase c
    (fun a => let h := R.down a (ht a); ⟨h.tight, h.tube⟩)).comp_ray

theorem point_comp {t₀ : Hy ℝ} {t : Var ℝ} (c : Cc t)
    (ht : ∀ [Point], Active W → NearStd YY t₀ t) :
    Cc (Frame.point x.g (s.src x) t) :=
  Spin.comp_tx c (R.ray_comp c ht).fst

end Run

/-! ## Frames -/

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)

include R
local notation "Cc" => Comp (plan p) W

theorem gates {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) : Std YY b :=
  R.index (fun j => j.c.gates) hb

theorem knob_near {w : Hy Knob} (hw : Ev (w ∈ s.j.keys)) :
    ∀ [Point], Active W → NearStd YY (s.z₀ w) (x.z w) :=
  fun a => (R.close a).knobs hw

theorem start : Cc (x.z .initTime) := R.knobs (.of_forall ak_initTime)

theorem start_near :
    ∀ [Point], Active W → NearStd YY (s.z₀ .initTime) (x.z .initTime) :=
  R.knob_near (.of_forall ak_initTime)

theorem time {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Cc (x.z (.gateTime b)) :=
  R.knobs (hb.mono fun h => ak_gateTime h)

theorem time_near {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    ∀ [Point], Active W → NearStd YY (s.z₀ (.gateTime b)) (x.z (.gateTime b)) :=
  R.knob_near (hb.mono fun h => ak_gateTime h)

theorem init (i) : Cc (rawInit x.z i) :=
  .pi_fixed fun _ => R.knobs (.of_forall (ak_init _ _))

theorem raw {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) : Cc (rawFrame x.z b) :=
  .matrix_fixed fun _ _ => R.knobs (hb.mono fun h => ak_frame h _ _)

theorem col {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) (i) :
    Cc ((rawFrame x.z b).col i) :=
  .pi_fixed fun _ => (R.raw hb).entry _ _

theorem raw_near [Point] (a : Active W) {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    NearStd YY (rawFrame s.z₀ b) (rawFrame x.z b) :=
  R.near a ((R.gates hb).map fun b x => rawFrame (Input.z x) b)
    (filter_all _ => fun _ h => tendsto_matrix.mpr fun _ _ => h.knobs _ (ak_frame ¡hb _ _))

theorem col_near [Point] (a : Active W) {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) (i) :
    NearStd YY ((rawFrame s.z₀ b).col i) ((rawFrame x.z b).col i) :=
  R.near a ((R.gates hb).map fun b x => (rawFrame (Input.z x) b).col i)
    (filter_all _ => fun _ h => tendsto_pi_nhds.mpr fun _ => h.knobs _ (ak_frame ¡hb _ _))

theorem init_near [Point] (a : Active W) (i) :
    NearStd YY (rawInit s.z₀ i) (rawInit x.z i) :=
  R.near a (.const fun x => rawInit (Input.z x) i)
    (.of_forall fun _ h => tendsto_pi_nhds.mpr fun _ => h.knobs _ (ak_init _ _))

variable [MarkAPI]

theorem event_mem {w : Hy Cord} (hw : Ev (w ∈ s.j.c.cords)) :
    Ev ((s.samp s.base).event w ∈ interior s.U) :=
  filter_all _ => MarkAPI.event_in ¡(R.ref.works) ¡(R.ref.accepts) ¡hw

theorem gate_mem {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Ev ((s.samp s.base).gate b ∈ interior s.U) :=
  R.event_mem (w := .arm (.into ⟨b, 0⟩)) (hb.mono fun h => s.j.c.arm_mem_cords.mpr (into h 0))

variable [Frame.ReadingAPI] [ShortRayAPI] [ExecRayAPI] [Frame.RedExecAPI]

theorem seed : Cc (seedScreen x.g x.z (s.src x)) := by
  have h := R.ref_through_ev (s.z₀ .initTime)
  have hp : Ev (Frame.point s.g₀ (s.src s.base) (s.z₀ .initTime) ∈ interior s.U) :=
    h.mono Through.finish
  have cg := R.met hp (R.point_comp R.start (fun a => R.start_near a))
    (fun a => R.point_near a (R.start_near a))
  refine Spin.comp_init cg (R.ray_comp R.start (fun a => R.start_near a)).snd
    (R.init _) (R.init _) (R.init _) ?_
  intro _ a
  refine ⟨_, ?_, (((R.close a).scenery.metric hp (R.point_near a (R.start_near a))).value.prod
    ((R.ray_near a (R.start_near a)).snd.prod
      ((R.init_near a 0).prod ((R.init_near a 1).prod (R.init_near a 2)))))⟩
  exact filter_all _ => ⟨(¡h).lives.finish.1.sliced, (¡(R.ref.accepts)).valid.frames.seed⟩

theorem screen {t : Var ℝ} (c : Cc t)
    (hb : ∀ [Point], Active W → t ≲[level YY] 1) :
    Cc (redScreen x.g x.z (s.src x) t) := by
  refine Spin.comp_moved
    (ExecFlight.of_region R.metric R.start (R.ray_comp R.start (fun a => R.start_near a)) c ?_)
    R.seed
  intro _ a
  have hr : ‖t‖ ≲[level YY] 1 := by simp only [Real.norm_eq_abs]; ugrow [hb a]
  obtain ⟨_, ht⟩ := NearStd.of_bounded hr
  have hf := R.across a ht (R.start_near a)
  exact ⟨hf.tight, hf.tube⟩

theorem gate {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Cc ((s.samp x).gate b) := by
  by_cases k : Ev (b.kind = .write)
  · exact (R.point_comp (R.time hb) (fun a => R.time_near hb a)).congr
      (here_all (gateAt_write ¡k _ _ _).symm)
  have e : Ev (b ∈ s.j.c.emitters) :=
    filter_all _ => s.j.c.mem_emitters.mpr ⟨¡hb, ¡(ev_not.mpr k)⟩
  have c : Cc (logicEvent x.z b) :=
    Spin.comp_tx (R.time hb) (.pi_fixed fun _ => R.knobs (e.mono fun h => ak_gatePos h _))
  exact c.congr (here_all (ite_eq_right ¡(ev_not.mpr k)).symm)

theorem gate_met {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Cc (x.g ((s.samp x).gate b)) :=
  R.met (R.gate_mem hb) (R.gate hb) (fun a => R.gate_near a hb)

theorem scale {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Cc ((s.samp x).scale b) :=
  Spin.comp_size (R.gate_met hb) (R.col hb 0)

theorem frame {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates)) :
    Cc ((s.samp x).frame b) := by
  have m : ∀ [Point], Active W → NearStd YY
      (s.g₀ ((s.samp s.base).gate b)) (x.g ((s.samp x).gate b)) :=
    fun a => ((R.close a).scenery.metric (R.gate_mem hb) (R.gate_near a hb)).value
  by_cases k : Ev (b.kind = .write)
  · refine (Spin.comp_frame (R.gate_met hb)
      (R.ray_comp (R.time hb) (fun a => R.time_near hb a)).snd (R.col hb 0)
      (R.screen (R.time hb) (fun a => (R.time_near hb a).bound)) ?_).congr
      (here_all (ite_eq_left ¡k).symm)
    intro _ a
    refine ⟨_, ?_, (m a).prod ((R.ray_near a (R.time_near hb a)).snd.prod (R.col_near a hb 0))⟩
    have hr := R.ref_through_ev (s.z₀ (.gateTime b))
    have he : Ev ((s.samp s.base).gate b =
        Frame.point s.g₀ (s.src s.base) (s.z₀ (.gateTime b))) :=
      filter_all _ => gateAt_write ¡k _ _ _
    exact filter_all _ => ⟨(¡he) ▸ ⟨(¡hr).lives.finish.1.sliced, (¡hr).lives.finish.2⟩,
      (¡(R.ref.accepts)).valid.frames.write _ (s.j.c.mem_writes.mpr ⟨¡hb, ¡k⟩)⟩
  refine (Spin.comp_repair (R.gate_met hb) (R.raw hb) ?_).congr
    (here_all (ite_eq_right ¡(ev_not.mpr k)).symm)
  intro _ a
  refine ⟨_, ?_, (m a).prod (R.raw_near a hb)⟩
  exact filter_all _ => (¡(R.ref.accepts)).valid.frames.logic _
    (s.j.c.mem_emitters.mpr ⟨¡hb, ¡(ev_not.mpr k)⟩)

end Run

/-! ## Normalizing the optical coordinate -/

theorem recenter {E : Type} [TopologicalSpace E] {x y z : Hy E}
    (h : NearStd YY x z) (e : Ev (x = y)) : NearStd YY y z :=
  ⟨h.std.congr e, fun U hU mem => h.near U hU <|
    filter_all _ => (congrArg (fun v => U ∈ 𝓝 v) ¡e).mpr ¡mem⟩

theorem yy_stage [Session] (p : Precision) : level YY ≤ level (plan p).stage :=
  Budget.level_mono (by change 9000 ≤ 10000; norm_num)

theorem yy_poly [Session] [Point] (p : Precision) : level YY ≤ (plan p).poly :=
  (yy_stage p).trans (plan p).stage_le_poly

theorem separated [Session] [Point] (p : Precision) {x y : Hy ℝ}
    (h : NearStd YY x y) (hx : Ev (x ≠ 0)) : 1 ≲[(plan p).poly] y :=
  (h.order_one hx).2.mono (yy_poly p)

theorem offset [Session] (p : Precision) {E : Type} [SeminormedAddCommGroup E]
    {x y : Hy E} (h : NearStd YY x y) {v : Hy E} (hv : ‖v‖ ≺[level (plan p).stage] 1) :
    NearStd YY x (y + v) :=
  h.of_close (by
    simp only [dist_eq_norm, add_sub_cancel_left]
    exact fun b => hv (b.mono (yy_stage p)))

/-- Local computability in a halo. -/
structure Reads [Session] (p : Precision) (W : Work) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]
    (k : Hy ℕ) (f : Var (E → F)) (z₀ : Hy E) : Prop where
  regular : ∀ [Point], Active W → ∀ z : Hy E, NearStd YY z₀ z → JetAt (level YY) k 1 f z
  sample : ∀ {z : Var E}, Comp (plan p) W z →
    (∀ [Point], Active W → NearStd YY z₀ z) → Comp (plan p) W (f z)

theorem Reads.derivative [Session] {p : Precision} {W : Work}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    {k : Hy ℕ} {f : Var (E → F)} {z₀ : Hy E} (h : Reads p W k f z₀)
    (hk : Ev (2 ≤ k)) {z v : Var E} (cz : Comp (plan p) W z)
    (hz : ∀ [Point], Active W → NearStd YY z₀ z)
    (cv : Comp (plan p) W v) : Comp (plan p) W (fderiv ℝ f z v) :=
  Comp.fderiv _ cv
    (fun a _ hy =>
      ((h.regular a _ (offset p (hz a) hy)).of_le hk).mono_budget (yy_poly p))
    (fun _ c hy => h.sample (cz.add c) (fun a => offset p (hz a) (hy a)))

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)

include R
local notation "Cc" => Comp (plan p) W

variable [MarkAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

theorem den_sep {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes))
    [Point] (a : Active W) : 1 ≲[(plan p).poly] writeDen s.j x.g x.z (s.src x) b :=
  separated p (R.near a
    (R.std.map₂ (R.index (fun j => j.c.writes) hb)
      (fun s b x => writeDen s.j (Input.g x) x.z (s.src x) b))
    (filter_all _ => fun _ h => h.den ¡hb))
    (filter_all _ => ((¡(R.trace a)).den_pos ¡hb).ne')

variable [Frame.RedExecAPI]

theorem optical {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes)) :
    Reads p W 2 (redOptical s.j x.g (s.src x)) ((s.samp s.base).gate b) where
  regular a _ hz := (R.nearJet a
    (R.std.map (fun s x => redOptical s.j (Input.g x) (s.src x))) hz (.const _)
    (filter_all _ => fun _ h => h.optical ¡hb)).jet
  sample {z} c h := by
    refine (R.alignment.coords (Frame.dilation_unit p W) c ?_).app 0
    intro _ a
    refine ⟨s.z₀ (.gateTime b), R.ref.knobs.app ((R.index (fun j => j.c.writes) hb).map _), ?_⟩
    have e : Ev ((s.samp s.base).gate b =
        Frame.point s.g₀ (s.src s.base) (s.z₀ (.gateTime b))) :=
      filter_all _ => gateAt_write (s.j.c.mem_writes.mp ¡hb).2 _ _ _
    exact recenter (h a) e

variable [ShortRayAPI] [ExecRayAPI]

theorem den {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes)) :
    Cc (writeDen s.j x.g x.z (s.src x) b) := by
  have hg := hb.mono fun h => at_write h
  simp only [writeDen, grad_dot]
  exact (R.optical hb).derivative (.of_forall le_rfl)
    (R.gate hg) (fun a => R.gate_near a hg) (R.col hg 0)

theorem v {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes)) {z : Var (V 4)} (c : Cc z)
    (h : ∀ [Point], Active W → NearStd YY ((s.samp s.base).gate b) z) :
    Cc ((s.samp x).v b z) :=
  ((R.optical hb).sample c h).div (R.den hb) (fun a => R.den_sep hb a)

end Run

/-! ## Access on bridges -/

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)
include R
local notation "Cc" => Comp (plan p) W

theorem cell [SkillExecAPI] {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    Cell.Access p W s.j.P (interior s.U) s.g₀ x.g
      ((s.k.setting n).cell s.g₀) ((s.k.setting n).cell x.g) :=
  Setting.Request.compute
    { setting := (R.ref.kit.map MarkKit.setting).app (R.index (fun j => j.c.nodes) hn)
      ref := R.ref.metric
      length := R.ref.job.map Job.P
      region := R.ref.region.map interior
      ready := filter_all _ => (¡(R.ref.ready)) _ ¡hn
      pass := filter_all _ => (¡(R.ref.accepts)).bridges.pass _ ¡hn
      keep := filter_all _ => (¡(R.ref.accepts)).bridges.keep _ ¡hn
      scenery := fun a => (R.close a).scenery.of_le (.of_forall (by omega))
        (R.ref.top.mono fun h => by have := loss h; omega)
      metric := R.metric
      period := R.period }

theorem rate [SkillExecAPI] {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    Cc ((s.samp x).rate n) :=
  (R.cell hn).chart.exponent.div R.period (fun _ =>
    separated p (.refl (R.ref.job.map Job.P)) (R.ref.works.mono fun h => h.job.1.ne'))

private abbrev window (y : Input) (n : Node) :=
  1 - y.u n * (y.z (.offset n .unstable) - y.z (.offset n .stable))

theorem limit [Point] (a : Active W) {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    NearStd YY 1 (window x n) :=
  recenter
    ((((R.slip_near a hn).prod (R.knob_near (hn.mono fun h => ak_offset h .unstable) a)).prod
      (R.knob_near (hn.mono fun h => ak_offset h .stable) a)).map_const
        (f := fun w => 1 - w.1.1 * (w.1.2 - w.2)) (by fun_prop))
    (.of_forall (by simp))

theorem open_comp {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    Cc (opening x.z x.u n) :=
  (Comp.real_pi.mul (R.slip hn)).div
    (Comp.one.sub ((R.slip hn).mul ((R.knobs (hn.mono fun h => ak_offset h _)).sub
      (R.knobs (hn.mono fun h => ak_offset h _)))))
    (fun a => separated p (R.limit a hn) (.of_forall one_ne_zero))

theorem opening_ge [Point] (a : Active W) {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    Ev (x.u n ≤ opening x.z x.u n) := by
  have hs : Ev (window x n ∈ Ioo 0 2) :=
    (R.limit a hn).ev (.const (· ∈ Ioo 0 2))
      (.of_forall (Ioo_mem_nhds zero_lt_one one_lt_two))
  exact filter_all _ => (le_div_iff₀ (¡hs).1).mpr
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((¡hs).2.le.trans Real.two_le_pi) (¡(R.pos a hn)).le))

variable [MarkAPI]

theorem detuning {n : Hy Node} (hn : Ev (n ∈ s.j.c.nodes)) :
    Detuning p W ((s.k.setting n).cell x.g).win (opening x.z x.u n) where
  comp := R.open_comp hn
  large := .of fun a => filter_all _ =>
    (¡((R.close a).width hn)).trans
      (mul_le_mul_of_nonneg_left (¡(R.opening_ge a hn)) (by positivity))
  small := .of fun a => filter_all _ => ((¡(R.accepts a)).valid.range _ ¡hn).2.2.le

theorem phase_U [SkillExecAPI] {b : Hy Socket} (hb : Ev (b ∈ s.j.c.sockets))
    {y : Var (V 4)} (cy : Cc y)
    (hy : ∀ [Point], Active W → NearStd YY ((s.samp s.base).event b.cord) y) :
    Cc ((s.samp x).U b y) := by
  have hn : Ev (b.bridge s.j.c ∈ s.j.c.nodes) :=
    filter_all _ => (¡(R.ref.works)).job.2.choose_spec.valid.socket_bridge ¡hb
  have hs := R.index (fun j => j.c.sockets) hb
  refine (R.knobs (hn.mono fun h => ak_speed h)).mul
    ((Cell.Access.phase (R.cell hn) ?_ ?_ ?_ ?_ cy hy (R.detuning hn)).add
      (R.period.mul (R.knobs (hn.mono fun h => ak_offset h _))))
  · exact (R.ref.kit.map MarkKit.reader).app hs
  · exact R.std.map₂ hs (fun s b => (s.samp s.base).event b.cord)
  · have event (s : Setup) (c) : (s.samp s.base).event c = eventAt s.g₀ s.z₀ (s.src s.base) c := by
      cases c <;> rfl
    exact filter_all _ => (event s b.cord) ▸ (¡(R.ref.accepts)).reader _ ¡hb
  · exact filter_all _ => (¡(R.ref.accepts)).within _ ¡hb

end Run

/-! ## Access in the coordinate patches -/

section
variable [Session] {p : Precision} {W : Work}

theorem yy_le : YY ≤ (plan p).stage := by
  change 9000 ≤ 10000
  omega

/-- Input near zero for reading. -/
structure Probe (p : Precision) (W : Work) {n : ℕ} (y : Var (V n)) : Prop where
  c : Comp (plan p) W y
  tiny : ∀ [Point], Active W → NearStd YY 0 y

namespace Probe
variable {n : ℕ} {y : Var (V n)}

theorem zero : Probe p W (n := n) 0 := ⟨.zero, fun _ => .const _⟩

theorem bound (h : Probe p W y) [Point] (a : Active W) :
    ‖y‖ ≲[level (plan p).stage] 1 :=
  (h.tiny a).bound_norm.mono (yy_stage p)

theorem tx {y : Var (V 3)} (h : Probe p W y) : Probe p W (tx 0 y) :=
  ⟨Spin.comp_tx .zero h.c, fun a => recenter
    (((NearStd.const (0 : ℝ)).prod (h.tiny a)).map_const (txCLE 3).continuous)
    (.of_forall (map_zero _))⟩

theorem access {E : Type} [Coords E] {f : Var (V n → E)}
    (h : ∀ y : Var (V n), Probe p W y → Comp (plan p) W (f y)) :
    AccessNear p W f 0 :=
  fun c t => h _ ⟨c, fun a => (NearStd.const 0).of_close (t a)⟩

end Probe

end

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)
include R
local notation "Cc" => Comp (plan p) W

theorem poly_index : Std (plan p).stage s.j :=
  R.ref.job.mono yy_le

theorem link_event {e : Hy Link} (he : Ev (e ∈ s.j.c.links)) :
    Cc (linkEvent x.z e) :=
  Spin.comp_tx (R.knobs (he.mono fun h => ak_linkTime h))
    (.pi_fixed fun _ => R.knobs (he.mono fun h => ak_linkPos h _))

theorem lat {e : Hy Link} (he : Ev (e ∈ s.j.c.links))
    {y : Var (V 3)} (h : Probe p W y) : Cc (linkLat s.j.d x.z e y) :=
  Comp.poly (by ustd [R.poly_index]) (fun _ hm => .pi_fixed fun _ =>
    R.knobs (filter_all _ => ak_x ¡he ¡hm _)) h.c h.bound

theorem high {b : Hy Gate} (hb : Ev (b ∈ s.j.c.emitters))
    {y : Var (V 4)} (h : Probe p W y) : Cc (nonlinear s.j.d x.z b y) :=
  Comp.poly (by ustd [R.poly_index]) (fun _ hm => .pi_fixed fun _ =>
    R.knobs (filter_all _ => ak_chart ¡hb ¡hm _)) h.c h.bound

theorem sheet {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes))
    {y : Var (V 4)} (h : Probe p W y) : Cc (quotient s.j.d x.z b y) :=
  Comp.poly (by ustd [R.poly_index]) (fun _ hm =>
    R.knobs (filter_all _ => ak_quotient ¡hb ¡hm)) h.c h.bound

variable [MarkAPI] [Frame.ReadingAPI] [ShortRayAPI] [ExecRayAPI] [Frame.RedExecAPI]

theorem event {w : Hy Cord} (hw : Ev (w ∈ s.j.c.cords)) :
    Cc ((s.samp x).event w) := by
  have h : Ev ((∃ a, w = .arm a) ∨ ∃ e, w = .link e) :=
    .of_forall (by intro; cases w <;> simp)
  simp only [ev_or, ev_exists] at h
  rcases h with ⟨a, ha⟩ | ⟨e, he⟩
  · have ha' : Ev (a.gate ∈ s.j.c.gates) :=
      filter_all _ => at_arm (s.j.c.arm_mem_cords.mp (¡ha ▸ ¡hw))
    exact (R.gate ha').congr (here_all by dsimp only; rw [¡ha]; rfl)
  · have he' : Ev (e ∈ s.j.c.links) :=
      filter_all _ => s.j.c.link_mem_cords.mp (¡he ▸ ¡hw)
    exact (R.link_event he').congr (here_all by dsimp only; rw [¡he]; rfl)

variable {b : Hy Gate}

theorem chart (hb : Ev (b ∈ s.j.c.gates)) {y : Var (V 4)} (h : Probe p W y) :
    Cc ((s.samp x).chart s.j.d b y) := by
  have c := (R.gate hb).add ((R.frame hb).mulVec h.c)
  by_cases k : Ev (b.kind = .write)
  · exact c.congr (here_all (ite_eq_left ¡k).symm)
  have hm : Ev (b ∈ s.j.c.emitters) := filter_all _ => emitter ¡hb ¡(ev_not.mpr k)
  exact (c.add (R.high hm h)).congr (here_all (ite_eq_right ¡(ev_not.mpr k)).symm)

variable [ReadingAPI]

theorem jac (hb : Ev (b ∈ s.j.c.gates)) {y : Var (V 4)} (h : Probe p W y) :
    Cc (jacmat ((s.samp x).chart s.j.d b) y) := by
  have r : Reads p W s.margin ((s.samp x).chart s.j.d b) 0 :=
    ⟨fun a _ hy => (R.chart_near a hb hy).jet, fun c t => R.chart hb ⟨c, t⟩⟩
  exact .matrix_fixed fun i j => (r.derivative
    (.of_forall (by intro; unfold Setup.margin Job.loss; omega))
    h.c h.tiny (Spin.comp_single j .one)).app i

variable [SkillExecAPI] [Frame.ZoomAPI]

theorem access : MarkKit.Access p W s.j s.k x.g x.z x.u where
  detune hn := (R.cell hn).chart.d
  opening hn := R.open_comp hn
  source := R.alignment.phase
  red := R.alignment.rates
  sample :=
    { rate := fun hn => R.rate hn
      event := fun hw => R.event hw
      gate := fun hb => R.gate hb
      scale := fun hb => R.scale hb
      frame := fun hb => R.frame hb
      U := fun hb _ c h => R.phase_U hb c
        (fun a => (R.event_near a (hb.mono fun m => s.j.c.mem_sockets.mp m)).of_close (h a))
      v := fun hb _ c h => R.v hb c
        (fun a => (R.gate_near a (hb.mono fun m => at_write m)).of_close (h a))
      linkLat := fun he => Probe.access fun _ => R.lat he
      quotient := fun hb => Probe.access fun _ => R.sheet hb
      chart := fun hb => Probe.access fun _ => R.chart hb
      jac := fun hb => Probe.access fun _ => R.jac hb }
  writeDen hb := R.den hb
  seedScreen := R.seed
  redScreen c h := R.screen c h

end Run

/-! ## Reading high derivatives -/

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)
include R
local notation "Cc" => Comp (plan p) W

/-- Read an output jet component. The convergence hypothesis uses
a dummy first argument to match convergence statements with parameters. -/
theorem read_jet {n : ℕ} (f : Hy (Input → V n → ℝ)) (std : Std YY f)
    (ht : Ev (∀ l : Filter Input, Trace s l →
      TendsCAt s.margin l (fun i y => f i y.2) (fun y => f s.base y.2)
        ((0 : ℝ), (0 : V n))))
    (sample : ∀ y : Var (V n), Probe p W y → Cc (f x y))
    {m : Hy (DKey n)} (hm : Ev (m.card ≤ s.j.depth)) :
    Cc (Taylor.coeff (f x) m) := by
  have ks : Std (plan p).stage m := (R.index (fun j => Taylor.through _ j.depth)
    (hm.mono fun h => Taylor.mem_through.mpr h)).mono yy_le
  have tiny (y : Hy (V n)) (hy : ‖y‖ ≺[level (plan p).stage] 1) : NearStd YY 0 y :=
    (NearStd.const 0).of_close (by
      simp only [dist_zero_right]; exact fun b => hy (b.mono (yy_stage p)))
  refine Comp.taylor_coeff (f x) ks (R.poly_index.map Job.depth)
    ⟨1, .const _, by simpa only [mul_one]⟩ ?_
    (fun y c h => sample y ⟨c, fun a => tiny _ (h a).1⟩)
  intro _ a y hy _
  have le : Ev (m.card + s.j.depth ≤ s.margin) :=
    hm.mono fun h => by unfold Setup.margin Job.loss; omega
  have d := ((R.nearJet a std (tiny _ hy) (R.std.map Setup.margin)
    (filter_all _ => fun l h => (tendsCAt_fixed.prodMk tendsCAt_id).andThen ((¡ht) l h))).jet.of_le
    le).mono_budget (yy_poly p)
  exact ⟨d.cd, d.iter (.of_forall le_rfl)⟩

/-! ## Lens data -/

section
variable [MarkAPI] [SkillExecAPI] [ReadingAPI]
    {e : Hy Link} (he : Ev (e ∈ s.j.c.links))
    {y : Var (V 3)} (h : Probe p W y)

include he h

theorem cut (k) : Cc ((s.samp x).cutPhase e k y) := by
  have c : Ev (.link e ∈ s.j.c.cords) := he.mono fun m => s.j.c.link_mem_cords.mpr m
  refine R.phase_U (b := .link e k) (c.mono fun m => s.j.c.mem_sockets.mpr m)
    ((R.link_event he).add h.tx.c) ?_
  intro _ a
  exact recenter (((R.event_near a c).prod (h.tx.tiny a)).map_const
    (continuous_fst.add continuous_snd)) (.of_forall (add_zero _))

theorem coords : Probe p W ((s.samp x).linkCoords s.j.d e y) where
  c := by
    apply Comp.pi_fixed
    intro i
    cases i using Fin.cases with
    | zero => exact (R.cut he h .stable).sub (R.cut he .zero .stable)
    | succ i => exact (R.lat he h).app i
  tiny a := recenter
    (R.nearJet a
      (R.std.map₂ (R.index (fun j => j.c.links) he)
        (fun s e x => (s.samp x).linkCoords s.j.d e))
      (h.tiny a) (R.std.map Setup.margin)
      (filter_all _ => fun _ t =>
        (tendsCAt_fixed.prodMk tendsCAt_id).andThen (t.readings.coords _ ¡he))).value
    (.of_forall (linkCoords_zero ..))

omit h in
theorem link (t : MarkKit.Extras p W s.j x.tilt) {m : Hy (DKey 3)}
    (hm : Ev (m.card ≤ s.j.depth)) :
    Cc (Taylor.coeff ((s.samp x).linkError s.j.d e (targetLink s.j.d x.tilt e)) m) := by
  have se := R.index (fun j => j.c.links) he
  refine R.read_jet (fun x => (s.samp x).linkError s.j.d e (targetLink s.j.d x.tilt e))
    (by ustd [R.std, se])
    (filter_all _ => fun _ h => tends_linkError h.samples (h.tilt_plot _) ¡he) ?_ hm
  intro y hy
  have a := R.coords he hy
  exact ((R.cut he hy .unstable).sub (R.cut he hy .stable)).sub
    (.poly (by ustd [R.poly_index]) (fun _ g =>
      (t.design.target he (g.mono fun m => Taylor.mem_through.mp m)).add
        (t.tilts (filter_all _ => ak_tilt ¡he ¡g))) a.c a.bound)

end
end Run

/-! ## Gate data -/

section
variable [Session] {p : Precision} {W : Work}
local notation "Cc" => Comp (plan p) W

theorem comp_sign (i : Fin 4) : Cc (sign i) := by
  by_cases h : i.val < 2
  · simp only [sign, ite_eq_left h]; exact .one
  · simp only [sign, ite_eq_right h]; exact .neg .one

theorem comp_eta : Cc (eta 4) := by
  apply Comp.matrix_fixed
  intro i j
  by_cases h : i = j
  · subst j
    by_cases k : i.val = 0
    · simp only [eta, diagonal_apply_eq, ite_eq_left k]; exact .neg .one
    · simp only [eta, diagonal_apply_eq, ite_eq_right k]; exact .one
  · simp only [eta, diagonal_apply_ne _ h]; exact .zero

theorem special {b y : Var (V 4)} {b₀ : Hy (V 4)} (c : Cc b)
    (n : ∀ [Point], Active W → NearStd YY b₀ b) (h : Probe p W y) :
    Cc (specialConformal b y) := by
  have r := Spin.comp_bil comp_eta h.c h.c
  refine (.smul (.inv ((Comp.one.sub (Comp.ofNat.mul (Spin.comp_bil comp_eta c h.c))).add
    ((Spin.comp_bil comp_eta c c).mul r)) ?_) (h.c.sub (r.smul c)))
  intro _ a
  refine separated p (((n a).prod (h.tiny a)).map_const
    (f := fun z => 1 - 2 * bil (eta 4) z.1 z.2 + bil (eta 4) z.1 z.1 * bil (eta 4) z.2 z.2)
    (by unfold bil; fun_prop)) ?_
  exact .of_forall (by simp [bil])

theorem weight {y : Var (V 4)} {b : Hy (V 4)} (c : Cc y)
    (n : ∀ [Point], Active W → NearStd YY b y) : Cc (Real.exp (-2 * y 0)) :=
  ((Comp.ofNat.neg).mul (c.app 0)).exp fun a =>
    ((n a).map_const (f := fun z => Real.exp (-2 * z 0)) (by fun_prop)).bound.mono (yy_poly p)

end

namespace Run
variable [Skill] [Session] {p : Precision} {W : Work} {s : Hy Setup} {x : Var Input}
  (R : Run p W s x)
include R
local notation "Cc" => Comp (plan p) W

theorem prescription (t : MarkKit.Extras p W s.j x.tilt)
    {a : Hy Arm} (ha : Ev (a ∈ s.j.c.arms)) {y : Var (V 4)} (h : Probe p W y) :
    Cc (targetPhase s.j.d x.z a y) := by
  refine (t.design.normal ha).dot ?_
  by_cases k : Ev (a.gate.kind = .write)
  · exact h.c.congr (here_all (ite_eq_left ¡k).symm)
  have m : Ev (.special a.gate ∈ s.j.keys) :=
    filter_all _ => ak_special (emitter (at_arm ¡ha) ¡(ev_not.mpr k))
  exact (special (Spin.comp_single _ (R.knobs m))
    (fun i => (R.knob_near m i).map_const (continuous_single (A := fun _ => ℝ) (0 : Fin 4))) h).congr
    (here_all (ite_eq_right ¡(ev_not.mpr k)).symm)

variable [MarkAPI] [ReadingAPI]

theorem mapped {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates))
    {y : Var (V 4)} (h : Probe p W y)
    [Point] (a : Active W) :
    NearStd YY ((s.samp s.base).gate b) ((s.samp x).chart s.j.d b y) :=
  recenter (R.chart_near a hb (h.tiny a)).value (.of_forall (chart_zero ..))

variable [Frame.ReadingAPI] [ShortRayAPI] [ExecRayAPI] [Frame.RedExecAPI]

theorem read_metric {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates))
    {y : Var (V 4)} (h : Probe p W y) :
    Cc ((s.samp x).metric s.j.d b y) := by
  have cx := R.chart hb h
  have v := R.met (R.gate_mem hb) cx (R.mapped hb h)
  have g := (weight cx (R.mapped hb h)).smul v
  have j := R.jac hb h
  have jt : Cc ((jacmat ((s.samp x).chart s.j.d b) y)ᵀ) :=
    .matrix_fixed fun i k => j.entry k i
  refine (.smul (.inv ((weight (R.gate hb) (fun a => R.gate_near a hb)).mul
    ((R.scale hb).pow 2)) ?_) ((jt.mat_mul g).mat_mul j))
  intro _ a
  exact separated p (((R.gate_near a hb).prod (R.scale_near a hb)).map_const
      (f := fun z => Real.exp (-2 * z.1 0) * z.2 ^ 2) (by fun_prop))
    (filter_all _ => mul_ne_zero (Real.exp_ne_zero _)
      (pow_ne_zero _ ((¡(R.trace a)).scale_pos _ ¡hb).ne'))

theorem metric_row {b : Hy Gate} (hb : Ev (b ∈ s.j.c.gates))
    (i k : Hy (Fin 4)) {m : Hy (DKey 4)} (hm : Ev (m.card ≤ s.j.depth)) :
    Cc (Taylor.coeff (fun y => (s.samp x).metric s.j.d b y i k) m) :=
  R.read_jet (fun x y => (s.samp x).metric s.j.d b y i k) (by
      have finite (l : Hy (Fin 4)) : Std YY l :=
        R.index (fun _ => Finset.univ) (.of_forall (Finset.mem_univ _))
      exact ((R.std.map₂ (R.gates hb) (fun s b i k x y => (s.samp x).metric s.j.d b y i k)).app
        (finite i)).app (finite k))
    (filter_all _ => fun _ h => tends_entry (h.readings.metric _ ¡hb) i k)
    (fun _ h => (R.read_metric hb h).entry i k) hm

variable [SkillExecAPI]

theorem phase {a : Hy Arm} (ha : Ev (a ∈ s.j.c.arms))
    {y : Var (V 4)} (h : Probe p W y) :
    Cc ((s.samp x).phase s.j.d a y) := by
  have hb := ha.mono fun m => at_arm m
  exact R.phase_U (b := .arm a) (ha.mono fun m =>
    s.j.c.mem_sockets.mpr (s.j.c.arm_mem_cords.mpr m))
    (R.chart hb h) (R.mapped hb h)

theorem phase_row (t : MarkKit.Extras p W s.j x.tilt)
    {a : Hy Arm} (ha : Ev (a ∈ s.j.c.arms))
    {m : Hy (DKey 3)} (hm : Ev (m.card ≤ s.j.depth)) :
    Cc (Taylor.coeff (fun y => (s.samp x).phaseError s.j.d a (tx 0 y)) m) :=
  R.read_jet (fun x y => (s.samp x).phaseError s.j.d a (tx 0 y))
    (by ustd [R.std, R.index (fun j => j.c.arms) ha])
    (filter_all _ => fun _ h => tends_slice h.samples ¡ha)
    (fun _ h => (R.phase ha h.tx).sub (R.prescription t ha h.tx)) hm

variable [Frame.ZoomAPI]

theorem write {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes))
    {y : Var (V 4)} (h : Probe p W y) :
    Cc ((s.samp x).writeError s.j.d b y) := by
  have g := hb.mono fun i => at_write i
  have v := R.v hb (R.chart g h) (R.mapped g h)
  have u i := R.phase (g.mono fun m => into m i) h
  exact .sub (.sub (.sum_univ _ (fun i => (comp_sign i).mul (u i))) (v.mul (u 0)))
    ((v.pow 2).mul (R.sheet hb h))

theorem write_row {b : Hy Gate} (hb : Ev (b ∈ s.j.c.writes))
    {m : Hy (DKey 4)} (hm : Ev (m.card ≤ s.j.depth)) :
    Cc (Taylor.coeff ((s.samp x).writeError s.j.d b) m) :=
  R.read_jet (fun x => (s.samp x).writeError s.j.d b)
    (by ustd [R.std, R.index (fun j => j.c.writes) hb])
    (filter_all _ => fun _ h => h.readings.writeError h.top _ ¡hb)
    (fun _ => R.write hb) hm

/-! ## Putting the readings together -/

theorem eval (t : MarkKit.Extras p W s.j x.tilt)
    {r : Hy Row} (hr : Ev (r ∈ s.j.rows)) :
    Cc (s.k.eval s.j x.g x.z x.u x.tilt r) := by
  -- Fix which kind of row.
  have cases : Ev ((∃ n, r = .rate n) ∨ (∃ e, r = .root e) ∨
      (∃ e m, r = .link e m) ∨ (∃ a m, r = .phase a m) ∨
      (∃ b m, r = .write b m) ∨ (∃ b i j m, r = .metric b i j m)) :=
    .of_forall (by intro; cases r <;> simp)
  have use_row {r' : Hy Row} (e : Ev (r = r'))
      (h : Ev (Row.active s.j.c s.j.d s.j.tier r') →
        Cc ((s.samp x).eval s.j.d x.tilt r')) :
      Cc ((s.samp x).eval s.j.d x.tilt r) :=
    (h (filter_all _ => ¡e ▸ mem_rows.mp ¡hr)).congr
      (here_all congrArg _ (¡e).symm)
  simp only [ev_or, ev_exists] at cases
  rcases cases with ⟨n, g⟩ | ⟨e, g⟩ | ⟨e, m, g⟩ | ⟨a, m, g⟩ | ⟨b, m, g⟩ | ⟨b, i, j, m, g⟩ <;>
    refine use_row g (fun h => ?_)
  · have hn := h.mono fun z => z.2
    exact (R.rate hn).sub (t.design.rate hn)
  · exact R.cut h .zero .stable
  · exact R.link (h.mono fun z => z.1) t (h.mono fun z => z.2)
  · exact R.phase_row t (h.mono fun z => z.1)
      (filter_all _ => (¡h).2.trans (phase_high (¡(R.ref.works)).job _))
  · exact R.write_row (h.mono fun z => z.2.1)
      (h.mono fun z => z.2.2.2.trans (Job.depth_of_top z.1).ge)
  · exact R.metric_row (h.mono fun z => at_logic z.2.1) i j
      (h.mono fun z => z.2.2.2.1.trans (Job.depth_of_top z.1).ge)

end Run

public theorem supply [Skill] [SkillExecAPI] [ReadingAPI]
    [MarkAPI] [Frame.ReadingAPI] [ShortRayAPI] [ExecRayAPI] [Frame.RedExecAPI]
    [Frame.ZoomAPI] : MarkExecAPI where
  compute := by
    intro _ p W j k U g₀ z₀ g z u h
    have r : Run p W ⟨j, k, U, g₀, z₀⟩ ⟨g, z, u, 0⟩ :=
      ⟨h, fun _ _ _ => by simp only [Pi.zero_apply]; ugrow []⟩
    exact r.access
  eval := by
    intro _ p W j k U g₀ z₀ g z u tilt b h t hb
    have r : Run p W ⟨j, k, U, g₀, z₀⟩ ⟨g, z, u, tilt⟩ := ⟨h, t.close⟩
    exact r.eval t hb

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.MarkExec.supply

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkExec
