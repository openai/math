module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Smooth execution of the marking kit

Proof of the plot part of the marking API; in particular openness of
acceptance and smooth evaluation on a fixed finite set of active keys.
Two details:
* reciprocal slip tends but is held fixed under differentiation, so that
  the resulting slot-clock plots need smoothness *through* zero detuning
  only in the allowed directions;
* first taking extra orders on knobs and tilts yields smooth rows; we then
  remove this requirement by evaluating a higher order function of the
  active knobs and tilts (finite-dimensional extension).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix Code
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open MarkKit

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {j : Job} {k : MarkKit} {m n : ℕ} {U : Set (V 4)} {l : Filter ι}
  {g : ι → E → Met} {g₀ : E → Met}
  {z : ι → E → Knob → ℝ} {z₀ : E → Knob → ℝ}
  {u : ι → Node → ℝ} {u₀ : Node → ℝ} {x : E}

lemma detune_any [CompleteSpace E] (hw : k.Works j m)
    (hn : n ≤ m+j.depth+40) (ha : k.Bridges j U (g₀ x))
    (hg : ∀ y ∈ interior U, PlotAt (n+60 : ℕ) l g g₀ (x,y)) :
    DetunePlot k j n U l g g₀ x := by
  have h p hp := (hw.setting p hp).plot hn (ha.pass _ hp)
    (fun _ hy => hg _ (ha.keep _ hp hy))
  constructor
  · exact .of_forall (fun y => @Bridges.mk k j U (g₀ y))
      ⊙ₑ ((eventually_all_finset _).mpr fun p hp => (h p hp).1)
      ⊙ₑ .of_forall (fun _ => ha.keep)
  · exact .of_forall (fun y => @Bridges.mk k j U (g y.1 y.2))
      ⊙ₑ ((eventually_all_finset _).mpr fun p hp => (h p hp).2.1)
      ⊙ₑ .of_forall (fun _ => ha.keep)
  · exact fun p hp => (h p hp).2.2.chart.d (valid_cell hw ha hp).chart.pos.le
  · exact fun p hp => (h p hp).2.2

lemma detune_plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → E → Met} {g₀} {a : E}
    (hw : k.Works j m) (ha : k.Bridges j U (g₀ a))
    (hg : ∀ y ∈ interior U, PlotAt (m + 60 : ℕ) l g g₀ (a,y)) :
    DetunePlot k j m U l g g₀ a :=
  detune_any hw (by omega) ha hg

/-- An input motion at metric order `m+loss`. Also index by knob order `n`;
this can go a bit above `m` for taking jet readings. -/
structure Motion (k : MarkKit) (j : Job) (m n : ℕ) (U : Set (V 4))
    (l : Filter ι)
    (g : ι → E → Met) (g₀ : E → Met)
    (z : ι → E → Knob → ℝ) (z₀ : E → Knob → ℝ)
    (u : ι → Node → ℝ) (u₀ : Node → ℝ) (x : E) : Prop where
  works : k.Works j m
  order : n ≤ m + j.depth + 10
  base : k.Accepts j U (g₀ x) (z₀ x) u₀
  plot : MetricPlot j (m+j.loss) (interior U) l g g₀ x
  knobs : TendsKnobsAt j n l z z₀ x
  slip : TendsSlip j l u u₀

namespace Motion

variable (h : Motion k j m n U l g g₀ z z₀ u u₀ x)
include h

lemma job : j.Good := h.works.job
lemma node {a} (ha : a ∈ j.c.sockets) : a.bridge j.c ∈ j.c.nodes :=
  h.job.valid.socket_bridge ha
lemma budget : n+2 ≤ m+j.loss := by have := j.loss_bound; have := h.order; omega
lemma two : 2 ≤ m+j.loss := (Nat.le_add_left ..).trans h.budget
lemma low : n ≤ m+j.loss := (Nat.le_add_right ..).trans h.budget

/-! ## Bridges and source -/

section
variable [CompleteSpace E]

lemma detune : DetunePlot k j (m+j.depth+20) U l g g₀ x :=
  detune_any h.works (by omega) h.base.bridges
    ((h.plot.of_le (by have := j.loss_bound; omega)).plot)

lemma rate {p} (hp : p ∈ j.c.nodes) :
    TendsCAt n l (fun i y => (k.sample j (g i y) (z i y) (u i)).rate p)
      (fun y => (k.sample j (g₀ y) (z₀ y) (u₀)).rate p) x := by
  have hr := (h.detune.cell _ hp).chart.exponent
    (valid_cell h.works h.base.bridges hp).chart
    (by have := h.order; omega : n+1 ≤ m+j.depth+20)
  exact hr.div tendsCAt_fixed h.job.1.ne'

variable [Frame.ReadingAPI]

lemma seed :
    Frame.SeedFollow j.a (m+j.loss) l (fun _ _ => j.P) g (fun _ _ => k.seed)
      (fun _ => j.P) g₀ (fun _ => k.seed) x (interior U) :=
  Frame.continue_seed h.two ⟨h.plot.periodic,h.plot.eventuallyPeriodic,tendsCAt_fixed⟩
    isOpen_interior ⟨present h.base.valid.basic, h.base.safe⟩
    (fun _ hf _ ht => h.plot.plot _ ((h.base.safe _ hf).1.mem _ (Icc_subset_uIcc ht)))
    continuousAt_const tendsto_const_nhds

lemma follows : Follows j (m+j.loss) l g g₀
    (fun i y => k.source j (g i y)) (fun y => k.source j (g₀ y)) x :=
  h.seed.follow

lemma source : TendsCAt n l (fun i y => k.source j (g i y)) (fun y => k.source j (g₀ y)) x :=
  (h.follows.facts h.two).tends_e (le_trans (Nat.le_succ _) h.budget)

lemma red : TendsCAt n l (fun i y => k.red j (g i y)) (fun y => k.red j (g₀ y)) x :=
  (h.follows.facts h.two).tends_read h.budget

end

/-! ## Events and frames -/

section
variable [Frame.ReadingAPI]

lemma prep₀ : Prep k j U (g₀ x) (z₀ x) u₀ := prep h.works h.base

lemma logic : TendsLogicAt j n l g g₀ z z₀ x := by
  have he {a} (ha : a ∈ j.c.emitters) := tendsCAt_id.prodMk (tends_logicEvent h.knobs ha)
  have hg {a} (ha : a ∈ j.c.emitters) := (h.plot.of_le h.low).plot _ (h.prep₀.logic_mem ha)
  exact ⟨fun ha => ((he ha).contDiffAt.continuousAt.tendsto.eventually (hg ha).regular).mono
      (fun _ hr => hr.sliced),
    fun ha => ((tendsto_fst.prodMk (he ha).tendsto).eventually (hg ha).eventually_regular).mono
      (fun _ hr => hr.sliced),
    fun ha => (he ha).andThen (hg ha).tends⟩

lemma metric_center {w} (hw : w ∈ j.c.cords) :
    PlotAt n l g g₀ (x,center k j (g₀ x) (z₀ x) w) :=
  (h.plot.of_le h.low).plot _ (h.prep₀.center_mem hw)

variable [CompleteSpace E] [FramesAPI]

lemma frames : TendsFramesAt j n l g g₀ z z₀ (fun i y => k.source j (g i y))
    (fun y => k.source j (g₀ y)) x :=
  FramesAPI.plot (h.follows.of_le h.budget) h.knobs h.logic h.base.valid.frames

lemma event {w} (hw : w ∈ j.c.cords) :
    TendsCAt n l (fun i y => center k j (g i y) (z i y) w)
      (fun y => center k j (g₀ y) (z₀ y) w) x := by
  cases w with
  | arm => exact h.frames.gate (at_arm (j.c.arm_mem_cords.mp hw))
  | link => exact tends_linkEvent h.knobs (j.c.link_mem_cords.mp hw)

end

lemma write [CompleteSpace E] [Frame.ReadingAPI] [Frame.ZoomAPI] (ht : j.tier = .top)
    {a} (ha : a ∈ j.c.writes) :
    TendsCAt n l
      (fun i y => writePhase j (g i y.1) (z i y.1) (k.source j (g i y.1)) a y.2)
      (fun y => writePhase j (g₀ y.1) (z₀ y.1) (k.source j (g₀ y.1)) a y.2)
      (x,gateAt (g₀ x) (z₀ x) (k.source j (g₀ x)) a) :=
  h.follows.tends_writePhase (by rw [Job.loss,ite_eq_left ht]; have := h.order; omega)
    (j.c.mem_writes.mp ha).2 (h.base.valid.frames.write _ ha)
    (h.knobs _ (ak_gateTime (at_write ha)))
    (.pi (fun _ => h.knobs _ (ak_frame (at_write ha) _ _)))

/-! ## Forced opening -/

def den (z : Knob → ℝ) (u : Node → ℝ) (p : Node) :=
  1 - u p * (z (.offset p .unstable) - z (.offset p .stable))

def factor (z : Knob → ℝ) (u : Node → ℝ) (p : Node) :=
  Real.pi / den z u p

omit h in
lemma opening_eq (z u p) : opening z u p = u p * factor z u p := by
  rw [opening, factor, ← mul_div_assoc, mul_comm Real.pi]; rfl

section
variable {p : Node} (hp : p ∈ j.c.nodes)
include hp

lemma tends_slip :
    TendsCAt n l (fun i _ => (u i) p) (fun _ => (u₀) p) x :=
  tendsCAt_const (h.slip _ hp).1

lemma tends_den :
    TendsCAt n l (fun i y => den (z i y) (u i) p) (fun y => den (z₀ y) (u₀) p) x :=
  tendsCAt_fixed.sub ((h.tends_slip hp).mul
    ((h.knobs _ (ak_offset hp _)).sub (h.knobs _ (ak_offset hp _))))

lemma tends_factor :
    TendsCAt n l (fun i y => factor (z i y) (u i) p) (fun y => factor (z₀ y) (u₀) p) x :=
  tendsCAt_fixed.div (h.tends_den hp) (h.base.valid.range _ hp).2.1.ne'

lemma tends_opening :
    TendsCAt n l (fun i y => opening (z i y) (u i) p) (fun y => opening (z₀ y) (u₀) p) x := by
  simp only [opening_eq]
  exact (h.tends_slip hp).mul (h.tends_factor hp)

lemma speed : ∀ᶠ y in 𝓝 x, 0 < z₀ y (.speed p) :=
  (h.knobs _ (ak_speed hp)).contDiffAt.continuousAt.tendsto.eventually
    (lt_mem_nhds (h.base.valid.margins.speed _ hp))

lemma range : ∀ᶠ y in 𝓝 x,
    InRange (z₀ y) (u₀) p (k.setting p).win := by
  have r := h.base.valid.range _ hp
  exact (.of_forall (fun _ => r.1) : ∀ᶠ _ in 𝓝 x, _).and
    (((h.tends_den hp).contDiffAt.continuousAt.tendsto.eventually (lt_mem_nhds r.2.1)).and
      ((h.tends_opening hp).contDiffAt.continuousAt.tendsto.eventually (gt_mem_nhds r.2.2)))

lemma eventually_speed : ∀ᶠ y in l ×ˢ 𝓝 x, 0 < z y.1 y.2 (.speed p) :=
  (h.knobs _ (ak_speed hp)).tendsto.eventually
    (lt_mem_nhds (h.base.valid.margins.speed _ hp))

lemma eventually_range : ∀ᶠ y in l ×ˢ 𝓝 x,
    InRange (z y.1 y.2) (u y.1) p (k.setting p).win := by
  have r := h.base.valid.range _ hp
  exact (tendsto_fst.eventually (h.slip _ hp).2).and
    (((h.tends_den hp).tendsto.eventually (lt_mem_nhds r.2.1)).and
      ((h.tends_opening hp).tendsto.eventually (gt_mem_nhds r.2.2)))

end

/-! ## Socket readings -/

variable [CompleteSpace E] [CellAPI]

section
variable {a : Socket} (ha : a ∈ j.c.sockets)
include ha

lemma reader : (k.reader a).Plot a.side (m+j.depth+20) l
    (fun i y => k.socketCell j (g i y) a)
    (fun y => k.socketCell j (g₀ y) a)
    j.P g g₀ x (interior U) (center k j (g₀ x) (z₀ x) a.cord) :=
  (h.detune.cell _ (h.node ha)).readerPlot (by omega)
    (valid_cell h.works h.base.bridges (h.node ha))
    (fun _ hy => (h.plot.plot _ hy).of_le (by
      have := j.loss_bound
      exact_mod_cast (by omega : m+j.depth+20+2 ≤ m+j.loss)))
    (h.base.reader _ ha) (by rw [interior_interior]; exact h.base.within _ ha)

omit ha [CellAPI] [CompleteSpace E] in
lemma down : (n : ℕ∞ω) ≤ (m+j.depth+20 : ℕ) :=
  lower (by have := h.order; omega)

lemma raw :
    TendsCAt n l
      (fun i y => (k.scan j (g i y.1) (z i y.1) (u i)).raw a y.2)
      (fun y => (k.scan j (g₀ y.1) (z₀ y.1) u₀).raw a y.2)
      (x,center k j (g₀ x) (z₀ x) a.cord) := by
  have hp := h.node ha
  have hs := h.slip _ hp
  have r := h.base.valid.range _ hp
  have hf := ((h.reader ha).phase hs.1 hs.2
    (by exact div_pos Real.pi_pos r.2.1 : 0 < factor (z₀ x) u₀ (a.bridge j.c))
    (by rw [← opening_eq]; exact opening_in r)).of_le h.down
  simp only [scan, opening_eq]
  exact (tendsCAt_fst.prodMk ((h.tends_factor hp).fst'.prodMk tendsCAt_snd)).andThen hf

lemma phase :
    TendsCAt n l
      (fun i y => (k.sample j (g i y.1) (z i y.1) (u i)).U a y.2)
      (fun y => (k.sample j (g₀ y.1) (z₀ y.1) u₀).U a y.2)
      (x,center k j (g₀ x) (z₀ x) a.cord) :=
  have hp := h.node ha
  (h.knobs _ (ak_speed hp)).fst'.mul
    ((h.raw ha).add (tendsCAt_fixed.mul (h.knobs _ (ak_offset hp _)).fst'))

end

variable [FramesAPI] [Frame.ReadingAPI]

section
variable {a : Socket} (ha : a ∈ j.c.sockets)
include ha

lemma address :
    TendsCAt n l (fun i y => ((k.scan j (g i y) (z i y) (u i)).address a).x)
      (fun y => ((k.scan j (g₀ y) (z₀ y) (u₀)).address a).x) x :=
  (tendsCAt_id.prodMk (h.event (cord ha))).andThen ((h.reader ha).x.of_le h.down)

lemma direction :
    TendsCAt n l (fun i y => (k.scan j (g i y) (z i y) (u i)).direction j (g i y) a)
      (fun y => (k.scan j (g₀ y) (z₀ y) (u₀)).direction j (g₀ y) a) x :=
  (tendsCAt_id.prodMk (h.event (cord ha))).andThen ((h.reader ha).direction.of_le h.down)

lemma screen :
    TendsCAt n l (fun i y => (k.scan j (g i y) (z i y) (u i)).screen j (g i y) a)
      (fun y => (k.scan j (g₀ y) (z₀ y) (u₀)).screen j (g₀ y) a) x :=
  (tendsCAt_id.prodMk (h.event (cord ha))).andThen ((h.reader ha).screen.of_le h.down)

end

lemma linkSpin {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => k.linkSpin j (g i y) (z i y) (u i) e)
      (fun y => k.linkSpin j (g₀ y) (z₀ y) (u₀) e) x :=
  have hw := j.c.link_mem_cords.mpr he
  have hg := (tendsCAt_id.prodMk (h.event hw)).andThen (h.metric_center hw).tends
  (hg.prodMk ((h.screen (link_socket he _)).prodMk (h.screen (link_socket he _)))).post
    Spin.contDiff_ratio.contDiffAt

/-! ## Packing the results -/

lemma reader_pass {a} (ha : a ∈ j.c.sockets) :
    ∀ᶠ y in 𝓝 x, KitPass k j (g₀ y) a (center k j (g₀ y) (z₀ y) a.cord) :=
  (tendsCAt_id.prodMk (h.event (cord ha))).contDiffAt.continuousAt.tendsto.eventually
    (h.reader ha).pass₀

lemma prepared : ∀ᶠ y in 𝓝 x, Prep k j U (g₀ y) (z₀ y) (u₀) :=
  .of_forall (fun y => @Prep.mk k j U (g₀ y) (z₀ y) (u₀) h.prep₀.works)
    ⊙ₑ h.detune.bridges
    ⊙ₑ (h.seed.hit.mono fun _ t => t.safe)
    ⊙ₑ (h.seed.hit.mono fun _ t => t.present)
    ⊙ₑ h.frames.ok
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.speed)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.range)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.reader_pass)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ ha => (h.reader ha).within₀)

lemma eventually_reader_pass {a} (ha : a ∈ j.c.sockets) :
    ∀ᶠ y in l ×ˢ 𝓝 x, KitPass k j (g y.1 y.2) a (center k j (g y.1 y.2) (z y.1 y.2) a.cord) :=
  (tendsto_fst.prodMk (tendsCAt_id.prodMk (h.event (cord ha))).tendsto).eventually
    (h.reader ha).pass

lemma eventually_prepared : ∀ᶠ y in l ×ˢ 𝓝 x, Prep k j U (g y.1 y.2) (z y.1 y.2) (u y.1) :=
  .of_forall (fun y => @Prep.mk k j U (g y.1 y.2) (z y.1 y.2) (u y.1) h.prep₀.works)
    ⊙ₑ h.detune.eventually_bridges
    ⊙ₑ (h.seed.eventually_hit.mono fun _ t => t.safe)
    ⊙ₑ (h.seed.eventually_hit.mono fun _ t => t.present)
    ⊙ₑ h.frames.eventually_ok
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.eventually_speed)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.eventually_range)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ => h.eventually_reader_pass)
    ⊙ₑ ((eventually_all_finset _).mpr fun _ ha => (h.reader ha).within)

variable [Frame.ZoomAPI]

lemma sample :
    TendsSampleAt j n l (fun i y => k.sample j (g i y) (z i y) (u i))
      (fun y => k.sample j (g₀ y) (z₀ y) u₀) x where
  knob := h.knobs
  rate _ := h.rate
  gate _ := h.frames.gate
  scale _ := h.frames.scale
  frame _ := h.frames.frame
  g _ hw := by rw [event_center]; exact (h.metric_center hw).tends
  U _ ha := by rw [event_center]; exact h.phase ha
  v ht _ := h.write ht

lemma readings :
    TendsReadingsAt j n l (fun i y => k.sample j (g i y) (z i y) (u i))
      (fun y => k.sample j (g₀ y) (z₀ y) u₀) x :=
  tends h.sample h.job fun _ ha => ((geometry h.job h.base.valid.basic).regular.tetrad _ ha).scale.ne'

end Motion

/-! ## High knob order gives acceptance, regularity and row smoothness -/

lemma ev_slice {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → E → F → G} {f₀ : E → F → G} {e : ι → E → F} {e₀}
    (he : TendsCAt n l e e₀ x)
    (hf : TendsCAt n l (fun i y => f i y.1 y.2) (fun y => f₀ y.1 y.2) (x,e₀ x))
    {d : ℕ} (hd : d ≤ n) :
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ d (f₀ y) (e₀ y)) ∧
    ∀ᶠ y in l ×ˢ 𝓝 x, ContDiffAt ℝ d (f y.1 y.2) (e y.1 y.2) :=
  have t := tendsCAt_id.prodMk he
  ⟨(t.contDiffAt.continuousAt.tendsto.eventually
      ((hf.contDiffAt.of_le (lower hd)).eventually (by simp))).mono fun _ h =>
        h.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    ((tendsto_fst.prodMk t.tendsto).eventually
      (hf.eventually_contDiffAt (lower hd) (by simp))).mono fun y h =>
        h.comp (f := fun w => (y.2, w)) _ (contDiffAt_const.prodMk contDiffAt_id)⟩

def Evaluated (k : MarkKit) (j : Job) (U : Set (V 4)) (g : Met)
    (z : Knob → ℝ) (u : Node → ℝ) :=
  k.Accepts j U g z u ∧ (k.sample j g z u).Regular j

lemma evaluated [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] {g : Met} {z : Knob → ℝ} {u : Node → ℝ}
    (hp : Prep k j U g z u) (hm : (k.sample j g z u).Margins j)
    (hg : ∀ w ∈ j.c.cords, ContDiffAt ℝ j.depth g ((k.sample j g z u).event w))
    (hs : ∀ a ∈ j.c.sockets, ContDiffAt ℝ j.depth ((k.sample j g z u).U a)
      ((k.sample j g z u).event a.cord))
    (hr : Frame.RayReg j.P g (k.source j g) (m+j.loss : ℕ)) :
    Evaluated k j U g z u :=
  ⟨hp.accepts hm,
    regular hp.job hp.basic hg hs (fun _ => hr.mono (lower (Nat.le_add_left ..)))⟩

section
variable [CompleteSpace E] [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma Motion.high (h : Motion k j m n U l g g₀ z z₀ u u₀ x) (hn : j.depth ≤ n) :
    (∀ᶠ y in 𝓝 x, Evaluated k j U (g₀ y) (z₀ y) u₀) ∧
    ∀ᶠ y in l ×ˢ 𝓝 x, Evaluated k j U (g y.1 y.2) (z y.1 y.2) (u y.1) := by
  have hm := h.readings.margins (h.job.depth.trans hn) h.base.valid.margins
  have hr := h.follows.facts h.two
  have G w hw := ev_slice (f := g) (f₀ := g₀)
    (h.readings.event w hw) (h.sample.g _ hw) hn
  have H a ha := ev_slice
    (f := fun i y => (k.sample j (g i y) (z i y) (u i)).U a)
    (f₀ := fun y => (k.sample j (g₀ y) (z₀ y) u₀).U a)
    (h.readings.event _ (cord ha)) (h.sample.U a ha) hn
  constructor
  · exact (.of_forall (fun _ => evaluated (m := m)))
      ⊙ₑ h.prepared ⊙ₑ hm.1
      ⊙ₑ ((eventually_all_finset _).mpr fun w hw => (G w hw).1)
      ⊙ₑ ((eventually_all_finset _).mpr fun a ha => (H a ha).1)
      ⊙ₑ hr.rayReg
  · exact (.of_forall (fun _ => evaluated (m := m)))
      ⊙ₑ h.eventually_prepared ⊙ₑ hm.2
      ⊙ₑ ((eventually_all_finset _).mpr fun w hw => (G w hw).2)
      ⊙ₑ ((eventually_all_finset _).mpr fun a ha => (H a ha).2)
      ⊙ₑ hr.eventually_rayReg

end

/-! ## Lifting to include active knobs and tilts as variables -/

lemma plot_comp {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : ι → D → E} {f₀ : D → E} {y : D}
    (h : MetricPlot j n U l g g₀ (f₀ y)) (t : TendsCAt n l f f₀ y) :
    MetricPlot j n U l (fun i y => g i (f i y)) (fun y => g₀ (f₀ y)) y where
  plot w hw :=
    have hg := h.plot w hw
    have tf := (t.fst' (y := w)).prodMk tendsCAt_snd
    ⟨tf.andThen hg.tends,
      tf.contDiffAt.continuousAt.tendsto.eventually hg.regular,
      (tendsto_fst.prodMk tf.tendsto).eventually hg.eventually_regular⟩
  periodic := t.contDiffAt.continuousAt.tendsto.eventually h.periodic
  eventuallyPeriodic := (tendsto_fst.prodMk t.tendsto).eventually h.eventuallyPeriodic

section
variable {α : Type}

def grab (s : Finset α) (f : α → ℝ) : s → ℝ := fun a => f a

lemma tends_grab {s : Finset α} {f : ι → E → α → ℝ} {f₀ : E → α → ℝ}
    (h : ∀ a ∈ s, TendsCAt n l (fun i y => f i y a) (fun y => f₀ y a) x) :
    TendsCAt n l (fun i y => grab s (f i y)) (fun y => grab s (f₀ y)) x :=
  .pi (fun a => h a a.2)

open Classical in
def put (s : Finset α) (f : α → ℝ) (a : s → ℝ) : α → ℝ :=
  fun b => if h : b ∈ s then a ⟨b,h⟩ else f b

lemma put_grab (s : Finset α) (f) : put s f (grab s f) = f :=
  funext (fun _ => by unfold put; split <;> rfl)

lemma tends_put {s : Finset α} {a : ι → E → s → ℝ} {a₀}
    (h : TendsCAt n l a a₀ x) (f : ι → E → α → ℝ) (f₀ : E → α → ℝ) {b} (hb : b ∈ s) :
    TendsCAt n l (fun i y => put s (f i y) (a i y) b)
      (fun y => put s (f₀ y) (a₀ y) b) x := by
  simp only [put,dite_eq_left hb]
  exact h.apply ⟨b,hb⟩

end

section
variable [CompleteSpace E] [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma Motion.lift (h : Motion k j m m U l g g₀ z z₀ u u₀ x)
    {v v₀} (tv : TendsTiltsAt j m l v v₀ x) :
    (∀ᶠ y in 𝓝 x, Evaluated k j U (g₀ y) (z₀ y) u₀) ∧
    (∀ᶠ y in l ×ˢ 𝓝 x, Evaluated k j U (g y.1 y.2) (z y.1 y.2) (u y.1)) ∧
    ∀ r ∈ j.rows,
      TendsCAt m l (fun i y => k.eval j (g i y) (z i y) (u i) (v i y) r)
        (fun y => k.eval j (g₀ y) (z₀ y) u₀ (v₀ y) r) x := by
  let F := E × (j.keys → ℝ) × (j.tilts → ℝ)
  -- graph of active parameters
  let c : F := (x,grab j.keys (z₀ x),grab j.tilts (v₀ x))
  have tg := tendsCAt_id.prodMk ((tends_grab h.knobs).prodMk (tends_grab tv))
  -- extended motion
  let knob (f : E → Knob → ℝ) (y : F) := put j.keys (f y.1) y.2.1
  let tilt (f : E → TiltKey → ℝ) (y : F) := put j.tilts (f y.1) y.2.2
  have H : Motion k j m (m+j.depth) U l (fun i y => g i y.1) (fun y => g₀ y.1)
      (fun i => knob (z i)) (knob z₀) u u₀ c :=
    ⟨h.works,by omega, by simpa only [c,knob,put_grab] using h.base,
      plot_comp h.plot tendsCAt_fst,
      fun b => tends_put tendsCAt_snd.fst _ _,h.slip⟩
  have T : TendsTiltsAt j (m+j.depth) l (fun i => tilt (v i)) (tilt v₀) c :=
    fun b => tends_put tendsCAt_snd.snd _ _
  obtain ⟨ha,hb⟩ := H.high (Nat.le_add_left ..)
  -- compose back
  refine ⟨?_,?_,fun r hr => ?_⟩
  · simpa only [knob,put_grab] using tg.contDiffAt.continuousAt.tendsto.eventually ha
  · simpa only [knob,put_grab] using (tendsto_fst.prodMk tg.tendsto).eventually hb
  · simpa only [knob,tilt,put_grab] using! tg.andThen (H.readings.eval T le_rfl hr)

end

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma execute {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → E → Met} {g₀} {z z₀ u u₀} {a : E}
    (hw : k.Works j m)
    (ha : k.Accepts j U (g₀ a) (z₀ a) u₀)
    (hg : MetricPlot j (m + j.loss) (interior U) l g g₀ a)
    (hz : TendsKnobsAt j m l z z₀ a)
    (hu : TendsSlip j l u u₀) :
    Execution k j m U l g g₀ z z₀ u u₀ a := by
  have h : Motion k j m m U l g g₀ z z₀ u u₀ a :=
    ⟨hw,by omega,ha,hg,hz,hu⟩
  obtain ⟨h₀,h₁,_⟩ := h.lift (v := 0) (v₀ := 0) (fun _ _ => tendsCAt_fixed)
  refine
    { accepts := h₀.mono fun _ he => he.1
      eventually_accepts := h₁.mono fun _ he => he.1
      regular := h₀.mono fun _ he => he.2
      eventually_regular := h₁.mono fun _ he => he.2
      detunePlot := h.detune
      source := h.source
      red := h.red
      sample := h.sample
      address := fun _ => h.address
      direction := fun _ => h.direction
      linkSpin := fun _ => h.linkSpin
      eval := fun tv _ hr => (h.lift tv).2.2 _ hr
      pick := fun x hx => ?_
      screen := fun x hx => ?_
      active := fun x hx => ?_
      eventually_active := fun x hx => ?_
      sample_more := fun t =>
        (show Motion k j m (m+j.depth) U l g g₀ z z₀ u u₀ a
         from ⟨hw,by omega,ha,hg,t,hu⟩).sample }
    <;> rw [event_center]
  · exact (h.reader hx).x.of_le (lower (by omega))
  · exact (h.reader hx).screen.of_le (lower (by omega))
  · filter_upwards [continuousAt_fst.tendsto.eventually h.prepared,(h.reader hx).pass₀] with y p hp
    exact p.active hx hp
  · filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h.eventually_prepared,
      (h.reader hx).pass] with y p hp
    exact p.active hx hp

end

/-! ## Convergence without smooth parameters -/

variable {ι : Type} {j : Job} {k : MarkKit} {m : ℕ} {U : Set (V 4)} {l : Filter ι}
  {g : ι → Met} {g₀ : Met}
  {z : ι → Knob → ℝ} {z₀ : Knob → ℝ}
  {u : ι → Node → ℝ} {u₀ : Node → ℝ}

lemma motion (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hz : TendsKnobs j l z z₀) (hu : TendsSlip j l u u₀) :
    Motion k j 0 (j.depth+10) U l
      (fun i _ => g i) (fun _ => g₀) (fun i _ => z i) (fun _ => z₀) u u₀ (0:ℝ) :=
  ⟨hw.of_le (Nat.zero_le _),by omega,ha,
    by rw [zero_add]; exact hg.dummy (by have := j.loss_bound; omega) _,
    hz.dummy _ _,hu⟩

lemma still (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
    (hr : MetricOn j.loss (interior U) g₀) :
    Motion k j 0 (j.depth+10) U (⊥ : Filter Unit)
      (fun _ _ => g₀) (fun _ => g₀) (fun _ _ => z₀) (fun _ => z₀) (fun _ => u₀) u₀ (0:ℝ) :=
  motion hw ha
    ⟨fun _ hy => (hr _ hy).2.tendsCAt,fun _ hy => (hr _ hy).1,
      fun _ _ => by simp,ha.periodic,by simp⟩
    (fun _ _ => tendsto_const_nhds) (fun _ _ => ⟨tendsto_const_nhds,by simp⟩)

lemma cd_phase_kit [CellAPI] (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
    (hr : MetricOn j.loss (interior U) g₀) {a} (hx : a ∈ j.c.sockets) :
    ContDiffAt ℝ (j.depth+10 : ℕ) ((k.sample j g₀ z₀ u₀).U a)
      ((k.sample j g₀ z₀ u₀).event a.cord) := by
  rw [event_center]
  exact ((still hw ha hr).phase hx).contDiffAt.comp _
    (contDiffAt_const.prodMk contDiffAt_id)

section
variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma regular_kit {j : Job} {k : MarkKit} {m U g z u}
    (hw : k.Works j m) (ha : k.Accepts j U g z u)
    (hr : MetricOn j.loss (interior U) g) :
    (k.sample j g z u).Regular j :=
  ((still hw ha hr).high (by omega)).1.self_of_nhds.2

lemma eventually_accepts {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z z₀ u u₀}
    (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hz : TendsKnobs j l z z₀) (hu : TendsSlip j l u u₀) :
    ∀ᶠ i in l, k.Accepts j U (g i) (z i) (u i) :=
  ((tendsto_id.prodMk tendsto_const_nhds).eventually
    ((motion hw ha hg hz hu).high (by omega)).2).mono fun _ h => h.1

end

/-! ## Drift around a mounted mark -/

structure Drift (k : MarkKit) (j : Job) (U : Set (V 4)) (l : Filter ι) (g : ι → Met)
    (g₀ : Met) (z : ι → Knob → ℝ) (z₀ : Knob → ℝ) (p₀ : Program) : Prop where
  works : k.Works j 0
  mount : k.Mounted j U g₀ z₀ p₀
  metric : TendsMetric j j.loss (interior U) l g g₀
  knobs : TendsKnobs j l z z₀

namespace Drift

variable {p₀ : Program} (h : Drift k j U l g g₀ z z₀ p₀)
include h

lemma job : j.Good := h.works.job
lemma cert : Cert (k.scan j g₀ z₀ 0) j g₀ z₀ p₀ := Mark.cert h.works h.mount

lemma motion :
    Motion k j 0 (j.depth+10) U l
      (fun i _ => g i) (fun _ => g₀) (fun i _ => z i) (fun _ => z₀) (fun _ => 0) 0 (0:ℝ) :=
  Mark.motion h.works h.mount.accepts h.metric h.knobs (tendsSlip_zero j l)

lemma accepts [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] :
    ∀ᶠ i in l, k.Accepts j U (g i) (z i) 0 :=
  eventually_accepts h.works h.mount.accepts h.metric h.knobs (tendsSlip_zero j l)

lemma cell {n} (hn : n ∈ j.c.nodes) :
    TendsBox 1 l (fun i => (k.setting n).cell (g i)) ((k.setting n).cell g₀) :=
  ((h.motion.detune.cell _ hn).of_le (by omega)).boxAt

section
variable {n : Node} (hn : n ∈ j.c.nodes)
include hn

lemma valid₀ : ((k.setting n).cell g₀).Valid j.P g₀ :=
  h.cert.basic.cell _ hn

lemma bridge₀ : ((k.setting n).cell g₀).dir 0 = p₀.bridge n :=
  h.cert.rep.bridge _ hn

lemma valid : ∀ᶠ i in l, ((k.setting n).cell (g i)).Valid j.P (g i) :=
  ((tendsto_id.prodMk tendsto_const_nhds).eventually h.motion.detune.eventually_bridges).mono
    fun _ hb => valid_cell h.works hb hn

variable [CellAPI]

lemma bridge :
    Tendsto (fun i => ((k.setting n).cell (g i)).dir 0) l (𝓝 (p₀.bridge n)) := by
  rw [← h.bridge₀ hn]
  have hc := (h.valid₀ hn).chart
  exact (((h.cell hn).convergence (h.valid₀ hn)).dir
    (by rw [norm_zero]; exact (hc.pos.trans hc.larger).le)).tendsto_apply tendsto_const_nhds

lemma pin [BridgeAPI] {e : ι → Bichar.Phase} (he : Tendsto e l (𝓝 (p₀.bridge n))) :
    ∀ᶠ i in l, rad (e i).2 = 1 → ray (g i) 0 (e i) j.P = e i →
      k.detune j (g i) n = 0 ∧ ((k.setting n).cell (g i)).dir 0 = e i := by
  rw [← h.bridge₀ hn] at he
  have hv := h.valid₀ hn
  filter_upwards [h.valid hn, (tendsto_id.prodMk he).eventually
    (((h.cell hn).convergence hv).inside (hv.facts.inside_dir
      (by rw [norm_zero]; exact hv.chart.pos)))] with i v hi hu hf
  obtain ⟨d,q⟩ := v.of_fixed hi hf
  exact ⟨d,q.symm.trans (normed_eq hu)⟩

end

variable [Frame.ReadingAPI]

lemma source : Tendsto (fun i => k.source j (g i)) l (𝓝 p₀.source) := by
  rw [← h.cert.rep.source]
  exact h.motion.source.tendsto_apply tendsto_const_nhds

lemma capture_source {e : ι → Bichar.Phase} (he : Tendsto e l (𝓝 p₀.source)) :
    ∀ᶠ i in l, pRay (g i) 0 (e i) j.P = e i → k.source j (g i) = e i := by
  obtain ⟨C,hc⟩ := (h.motion.follows.facts h.motion.two).residual
  rw [← h.cert.rep.source] at he
  filter_upwards [(tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds he)).eventually hc]
    with i hi hf
  have hd : dist (e i) (k.source j (g i)) ≤ C * dist (e i) (pRay (g i) 0 (e i) j.P) := hi.2
  rw [hf,dist_self,mul_zero] at hd
  exact (dist_le_zero.mp hd).symm

variable [CellAPI] [FramesAPI]

lemma address {a} (ha : a ∈ j.c.sockets) :
    Tendsto (fun i => (k.scan j (g i) (z i) 0).address a)
      l (𝓝 ((k.scan j g₀ z₀ 0).address a)) :=
  Address.tendsto_iff.mpr
    ⟨.of_forall (fun _ => rfl),(h.motion.address ha).tendsto_apply tendsto_const_nhds⟩

lemma linkSpin {e} (he : e ∈ j.c.links) :
    Tendsto (fun i => k.linkSpin j (g i) (z i) 0 e) l (𝓝 (k.linkSpin j g₀ z₀ 0 e)) :=
  (h.motion.linkSpin he).tendsto_apply tendsto_const_nhds

lemma separated (hs : SpinsSeparated j.c (k.linkSpin j g₀ z₀ 0)) :
    ∀ᶠ i in l, SpinsSeparated j.c (k.linkSpin j (g i) (z i) 0) := by
  unfold SpinsSeparated
  simp only [eventually_all_finset]
  intro e he f hf
  refine eventually_all.mpr fun hne => eventually_all.mpr fun h1 => eventually_all.mpr fun h2 => ?_
  exact (((h.linkSpin he).pow 4 |>.sub ((h.linkSpin hf).pow 4)).eventually_ne
    (sub_ne_zero.mpr (hs e he f hf hne h1 h2))).mono fun i hi => sub_ne_zero.mp hi

lemma bundle [TailAPI] {p : ι → Program}
    (hi : ∀ᶠ i in l, k.Mounted j U (g i) (z i) (p i)) :
    ProgramBundle j l g p p₀ := by
  intro a ha
  have hb := (h.cert.pinned ha).bundle (h.cert.stays ha) (G := g)
    (hi.mono (fun _ hm =>
      ⟨(Mark.cert h.works hm).pinned ha,(Mark.cert h.works hm).stays ha⟩))
    (h.cell (h.cert.node ha)) (h.address ha)
  rw [← h.cert.bridge ha]
  intro S hS
  obtain ⟨r,hr⟩ := hb S hS
  refine ⟨r, ?_⟩
  filter_upwards [hi,hr] with i hm hd
  rw [← (Mark.cert h.works hm).time ha, ← (Mark.cert h.works hm).ray ha]
  exact hd

end Drift

variable [Frame.ReadingAPI] [CellAPI] [FramesAPI]

lemma tendsto_update {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z z₀ p}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hz : TendsKnobs j l z z₀) :
    Tendsto (fun i => (k.scan j (g i) (z i) 0).update j (g i) (z i) p) l (𝓝 p) := by
  have h : Drift k j U l g g₀ z z₀ p := ⟨hw.of_le (Nat.zero_le _),hm,hg,hz⟩
  refine Program.tendsto_iff.mpr ⟨fun b => ?_, fun n => ?_, fun w => ?_, h.source⟩
  · by_cases hb : b ∈ j.keys ∧ ¬ b.isOffset
    · simpa only [Readout.update,ite_eq_left hb,← hm.represents.compatible _ hb.1 hb.2]
        using hz _ hb.1
    · simp only [Readout.update,hb,ite_false]
      exact tendsto_const_nhds
  · by_cases hn : n ∈ j.c.nodes <;> simp only [Readout.update,hn,ite_true,ite_false]
    · exact h.bridge hn
    · exact tendsto_const_nhds
  · by_cases h' : w ∈ j.c.cords <;> simp only [Readout.update,h',ite_true,ite_false]
    · have ht := (h.motion.direction (socket h')).tendsto_apply tendsto_const_nhds
      have he := hm.represents.ray _ (socket h')
      rw [Cord.cord_socket] at he
      rw [← he]; exact ht
    · exact tendsto_const_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
