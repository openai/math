module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam

/-!
# Taking the marking kit down the ticket lane

We pull out the features of the station stream needed for reading the marks
(Hb) on tickets and exploiting genericity. As in Vp. The geometry is read in
the I footprint of the **physical site**, not in an extended solution.

* `Locker`: station with the header, marking solution, exact slip,
  detuning and zero rows for the requested tilt.
* `Procession`: motion (including that of the slots) and common marking kit.
  Includes the hypotheses to execute the kit in a dummy plot, giving convergence
  also for the phases.
* `KitLane`: these facts applied to the current ensemble. In particular,
  given a tiny request, there's ordinary motion along the conditional
  ultrafilter, toward the generic station. Slot convergence here uses
  a *fixed* turf; the turf is eventually constant on the fibre.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

open Ultra Param Cal Filter
open Venue (site)
open Display (cmd)
open scoped Topology Matrix.Norms.Elementwise

def socketRegion : Set (V 4) := {x | rad (sp x) < 0.133}

lemma keyhole_subset_socketRegion : keyhole ⊆ socketRegion :=
  fun x h => lt_trans (a := rad (sp x)) h (show (0.130 : ℝ) < 0.133 by norm_num)

variable [Bench] [Display]

structure SameKit (s t : Station) : Prop where
  job : (cmd t).job = (cmd s).job
  kit : (cmd t).kit = (cmd s).kit
  presets : ∀ i ∈ (cmd s).job.presets, (cmd t).knobs i = (cmd s).knobs i

variable [Scope] [Venue] [SiteCore] [SiteData]

structure Locker (e : Env) (P : ℝ) (s : Station) (q : Req) : Prop where
  surface : Surface e s
  story : Story e true (view s e.θ).toShow
  period : Scope.P s = P
  job : (cmd s).job = e.job P
  works : (cmd s).kit.Works (cmd s).job (8 * e.θ.J)
  accepts : (cmd s).kit.Accepts (cmd s).job keyhole (site s).i (cmd s).knobs (cmd s).slip
  source : (cmd s).kit.source (cmd s).job (site s).i = (site s).shell.red 0
  detune : ∀ n ∈ (cmd s).job.c.nodes,
    (cmd s).kit.detune (cmd s).job (site s).i n = -((cmd s).opening n ^ 2)
  slip : (cmd s).slip = q.slip
  tilt : (cmd s).tilt = q.tilt
  rows :
    ((cmd s).kit.sample (cmd s).job (site s).i (cmd s).knobs (cmd s).slip).ZeroRows
      (cmd s).job q.tilt

theorem Locker.site_period {e : Env} {P : ℝ} {s : Station} {q : Req}
    (h : Locker e P s q) : (site s).P = P :=
  h.surface.period.trans h.period

variable {ι : Type}

structure Procession (e : Env) (P : ℝ) (s : Station) (a : Req)
    (l : Filter ι) (t : ι → Station) (q : ι → Req) : Prop where
  base : Locker e P s a
  keyed : Keyed e (site s) (cmd s)
  eventually : ∀ᶠ i in l, Locker e P (t i) (q i)
  same : ∀ᶠ i in l, SameKit s (t i)
  strong : StrongShell e.farm l (fun i => (site (t i)).shell) (site s).shell
  rates : Tendsto (fun i => Scope.rates (t i)) l (𝓝 (Scope.rates s))
  slots : TendsCOn ↑(e.θ.S * 9 / 10) l (fun i => Display.slots (t i) e.θ)
    (Display.slots s e.θ) Set.univ
  metric : Hb.TendsMetric (cmd s).job (8 * e.θ.J + (cmd s).job.loss) socketRegion l
    (fun i => (site (t i)).i) (site s).i
  knobs : Hb.TendsKnobs (cmd s).job l (fun i => (cmd (t i)).knobs) (cmd s).knobs
  slip : Hb.TendsSlip (cmd s).job l (fun i => (cmd (t i)).slip) 0

namespace Procession

variable {e : Env} {P : ℝ} {s : Station} {a : Req}
  {l : Filter ι} {t : ι → Station} {q : ι → Req}
  (h : Procession e P s a l t q)
include h

lemma execute [Hb.MarkAPI] :
    (cmd s).kit.Execution (cmd s).job (8 * e.θ.J) keyhole l
      (fun i _ => (site (t i)).i) (fun _ => (site s).i)
      (fun i _ => (cmd (t i)).knobs) (fun _ => (cmd s).knobs)
      (fun i => (cmd (t i)).slip) 0 (0 : ℝ) :=
  Hb.MarkAPI.execute_dummy h.base.works h.keyed.mounted.accepts
    (h.metric.mono (interior_subset.trans keyhole_subset_socketRegion)) h.knobs h.slip

lemma reindex {κ : Type} {m : Filter κ} {f : κ → ι} (hf : Tendsto f m l) :
    Procession e P s a m (fun j => t (f j)) (fun j => q (f j)) where
  base := h.base
  keyed := h.keyed
  eventually := hf.eventually h.eventually
  same := hf.eventually h.same
  strong := h.strong.reindex hf
  rates := h.rates.comp hf
  slots _ hx := (h.slots _ hx).reindex hf
  metric := {
    tends := fun y hy => (h.metric.tends y hy).reindex hf
    base := h.metric.base
    sliced := fun y hy => (hf.prodMap tendsto_id).eventually (h.metric.sliced y hy)
    periodic := h.metric.periodic
    eventuallyPeriodic := hf.eventually h.metric.eventuallyPeriodic
  }
  knobs _ ha := (h.knobs _ ha).comp hf
  slip _ hn := ⟨(h.slip _ hn).1.comp hf, hf.eventually (h.slip _ hn).2⟩

end Procession

variable [Stock] [Channel] [CoreSeed] [Device] [Program]

class KitLane : Prop where
  now : Ev (Procession labEnv cal.P generic baseReq current Prod.fst Prod.snd)

namespace KitLane

variable [ChannelOK] [KitLane] {q : Hy Req}

lemma ticket [Fork] [CoreSeedOK] [DeviceOK] (hq : IsTiny q) :
    Ev (Locker labEnv cal.P (factory q) q) :=
  (ChannelOK.current_near hq).ev
    (std_labEnv.map₂ std_cal_P fun e p (x : Station × Req) => Locker e p x.1 x.2)
    (KitLane.now.mono Procession.eventually)

lemma same [StockOK] (hq : IsTiny q) :
    Ev (SameKit generic (factory q)) :=
  (ChannelOK.current_near hq).ev
    (StockOK.std_generic.map fun s (x : Station × Req) => SameKit s x.1)
    (KitLane.now.mono Procession.same)

/-- Ordinary motion along a conditional ultrafilter.
For countably-generated filter statements use `now` before reindexing.
-/
lemma family (hq : IsTiny q) :
    Ev fun [i : UIdx] => Procession labEnv cal.P generic baseReq (Ultra.Frame.given YY i)
      (fun j => @factory _ _ j (@q j)) (@q) := by
  let f : Hy (Station × Req) := (factory q, q)
  have h := (nearAt_iff ChannelOK.current_std).mp (ChannelOK.current_near hq)
  filter_upwards [KitLane.now, h] with i hi hfi
  exact hi.reindex (show Tendsto (@f) (Ultra.Frame.given YY i) current from hfi)

end KitLane

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
