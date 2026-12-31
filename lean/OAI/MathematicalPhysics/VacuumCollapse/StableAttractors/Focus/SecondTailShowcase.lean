module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailMast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Volume
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteCell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.CodesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation

/-!
# The exterior panel at a stage

Package the hypotheses used in both transports and the mean equation.
This includes precise Taylor-coefficient matching to the high metric
plot. Near the axis and assuming `Reads`, the same works for ports.

In detail:

* Work at a given tick `τ`. `Ticket` for identities and smoothness;
  `Show` for expenses, compatible with both testing regimes.
  `showcase`: need `Healthy` and through-`τ` `Dug`.
* `World.fan` for matching an actual panel with a ribbon plot:
  always usable for the optical residual (`Ticket.optic`);
  the full match `Ticket.fan` needs `Lit` (ports agree too),
  for which we must be near the axis with through-`τ` `Reads`.
* `warm_cold`: dichotomy of expenses at unit-like and small depth.
  In the first case `Show.tame` gives unit-cost estimates for the panel.
  In the second case we have a `Center`, hence access to ribbon
  estimates like `Mast.eik`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Band Set Filter Topology Veil ER Job.Venue
open scoped Accelerate

variable {c : Source.Config} {j : Job c}
variable {G : Gauge} {I : Set ℝ} {τ : Tick} {v : j.Venue} {pin : Bool}

namespace World
abbrev log (w : World j) := w.scroll.toLogbook

/-- Internal ticket through tick `τ`. -/
structure Ticket (v : j.Venue) (pin : Bool) (τ : Tick) (w : World j) : Prop
    extends Shape v pin w, Scene v where
  dark : Dark v (j.w / 2) w
  card : Scorecard j w.log
  sings : ∀ i ≤ τ, w.log.error j i = 0

/-- Expenses. The trench is solved through `τ`, and unconditional
estimates hold at *every* tick. -/
structure Show (v : j.Venue) (pin : Bool) (τ : Tick)
    (G : Gauge) (I : Set ℝ) (w : ℋ (World j)) : Prop where
  ticket : Ev (Ticket v pin τ w)
  sustain : Sustain j G I w.log τ
  phase (t : Tick) : Scroll.Bounds v 1 G I (w t).phase
  inc (t : Tick) : v.IncPhase G I (w t).phase
  ink (t : Tick) (x : ℋ Pt) (_ : Ev (x ∈ j.arena ∧ x 0 ∈ I)) : UnitSym G (w t).ink x
  amp (a : Tone) : Scroll.Bounds v (fun x => j.ρ x ^ j.m) G I (w.scroll.A a)

end World

open World

lemma World.Ticket.ink_unit {w : World j} (h : Ticket v pin τ w)
    (l : ℝ) (t : Tick) (x : ℋ Pt) (hx : Ev (x ∈ j.arena ∧ x 0 ∈ Iio l)) :
    UnitSym ordinary (w t).ink x := by
  obtain ⟨_, y, hy, cv⟩ := h.ground.recenter x (hx.mono fun h => h.1.1)
  refine j.sym_lid (j.arena_dense h.ground.deck) (fun _ m => h.smooth t _ m.1) ?_ hx cv
    (fun n => h.smooth t _ ((j.D.wedge_echo _ (h.ground.deck.nest.echo.int_mul n)).mpr hy))
  have hb := h.beat t
  unfold Rhythm at hb
  split at hb
  · exact .inr (fun _ _ => hb _)
  · exact .inl (fun _ _ _ => echo_per hb _ _)

namespace Track.Fits

variable {s : Track j} (hs : Fits s) {w : ℋ (World j)} (hw : s.Healthy w)

include hs hw

lemma showcase (hd : ∀ t ≤ τ, Dug s.K w t) :
    Both s.K (Show s.v s.pin τ) w := by
  have score := hw.score hs.ground
  have sings : Ev (∀ t ≤ τ, w.log.error j t = 0) :=
    ev_ticks_le fun _ ht => (hd _ ht).now.error.mono fun h => funext fun _ => h trivial
  have ticket : Ev (Ticket s.v s.pin τ w) := by
    evt [hw.shape, hw.dark (by linarith only [hs.width.2, hs.four.1] : s.b < j.w / 2),
      score.card, sings] with shape dark card sings
    exact ⟨shape, hs.toScene, dark, card, sings⟩
  refine ⟨⟨ticket, ⟨score, sings, fun t ht => (hd t ht).now⟩,
    fun _ => (hw.safe _).phase.bounds.now, fun _ => (hw.safe _).phase.inc.now,
    fun _ _ hx => hw.inkBound _ _ (hx.mono And.left), fun a => (hw.ampFine a).bounds.now⟩, ?_⟩
  have td : Ev (∀ t ≤ τ, ClassicalTests (fun G I b => Trench j G I b t) w.log) :=
    ev_ticks_le fun t ht => (hd t ht).classic
  have ph : Ev (∀ t, ClassicalTests (Scroll.Bounds s.v 1) (w t).phase) :=
    Ev.forall_iff.mpr fun _ => (hw.safe _).phase.bounds.classic
  have inc : Ev (∀ t, ClassicalTests s.v.IncPhase (w t).phase) :=
    Ev.forall_iff.mpr fun _ => (hw.safe _).phase.inc.classic
  have amp : Ev (∀ t, ClassicalTests (Scroll.Bounds s.v (fun x => j.ρ x ^ j.m)) (w.scroll.A t)) :=
    Ev.forall_iff.mpr fun _ => (hw.ampFine _).bounds.classic
  evt [ticket, td, ph, inc, amp]
  exact fun l =>
    ⟨Ev.all ticket, ⟨ticket.card.score l, Ev.all ticket.sings, fun _ ht => td _ ht l⟩,
     fun t => ph t l, fun t => inc t l, ticket.ink_unit l, fun a => amp a l⟩

end Track.Fits

/-! ### Sampling the panel -/

namespace World

def optic (w : World j) (τ : Tick) := steps τ w.scroll.phase

def ports (w : World j) := fun p x => Ports.mk (((w.log.pedal j).ice p).data x) 0

def noise (w : World j) (τ : Tick) (ℓ : ℕ) (θ : ℝ) :=
  packets τ (hot ℓ θ) w.extPanel.a

def flag (w : World j) (τ : Tick) (a : ℕ → ℝ → Lane (Ten ℝ)) :=
  w.log.flag j τ (w.optic τ) a

/-- Actual panel plotted using the cusp lane for the low metric
and the pedal for the ink but a naive plot for phases and amplitudes.
Use when the amplitude estimates are not critical (i.e., for eikonal
or mean-mode estimates, not the fast wave residual in a beam). -/
def fan (w : World j) (τ : Tick) := w.flag τ (w.noise τ)

/-- The pedal provides port samples too (near the axis). -/
def Lit (τ : Tick) (w : World j) (d : ℝ) : Prop :=
  ∀ x ∈ shore d, x ∈ j.arena → Sample τ x cold w.extPanel.d w.ports

namespace Ticket
variable {w : World j} (h : Ticket v pin τ w) {x : Pt} (hx : x ∈ v.exterior)
include h hx

lemma metric [c.Ready] : Sample τ x cold w.extPanel.g (w.log.plank j τ) :=
  sample_cold w.log.metric (fun _ _ => h.neat.smetric _ _ hx.1) (fun _ _ => h.neat.metric.2 _)
    (h.card.plank_joint hx.1 _) fun _ ht =>
    .of_forall (h.card.plank_tc ht fun _ hi => h.sings _ (hi.trans ht))

lemma phase : Sample τ x cold w.extPanel.φ (w.optic τ) :=
  sample_cold w.scroll.phase (fun _ _ => h.neat.sphase _ _ hx) (fun _ _ => h.neat.phase.2 _)
    (steps_smooth _ (fun _ _ => h.neat.sphase _ _ hx)) fun _ ht =>
    .of_forall (tc_steps ht _)

lemma noise (ℓ θ) : Sample τ x (hot ℓ θ) w.extPanel.a (w.noise τ ℓ θ) :=
  sample_packets _ _ (fun _ _ => h.neat.samp _ _ hx)

lemma fan [c.Ready] {d} (hl : Lit τ w d) (hs : x ∈ shore d) :
    Band.Fits τ x w.extPanel (w.fan τ).plot :=
  ⟨h.actual hx _, h.metric hx, h.phase hx, hl _ hs hx.1, h.noise hx⟩

omit h in
lemma optic [c.Ready] {a : Tone} (h : Ticket v pin a.tick w) :
    w.extPanel.eik a x = avg a.tick (fun θ =>
      star (a.cis θ) * tc a.tick (w.fan a.tick).plot.eik x) := by
  -- Use an auxiliary plot with dummy ink to bypass the need for `Lit`.
  let b : Plot := { (w.fan a.tick).plot with ink := packets a.tick cold w.extPanel.d }
  have hs : Band.Fits a.tick x w.extPanel b :=
    ⟨h.actual hx _, h.metric hx, h.phase hx,
     sample_packets _ _ (fun _ _ => h.smooth _ _ hx.1.1), h.noise hx⟩
  exact hs.optic

end Ticket

end World

namespace Track.Fits

variable {s : Track j} (hs : Fits s) {w : ℋ (World j)} (hw : s.Healthy w)

private lemma port_plot (w : World j) (x : Pt) :
    (fun p => w.ports p x) = fun p =>
      Ports.mk ((pullFrozen ((w.scroll.plot p).play j).phi j.base.par.base).data x) 0 := by
  funext p
  have h : (w.log.high j p).phi = ((w.scroll.plot p).play j).phi :=
    congrArg Source.chart (Chord.trim_pose j (w.log.low j p))
  unfold World.ports Logbook.pedal
  dsimp only
  rw [h]

include hs hw

lemma lit [c.Ready] (hr : ∀ t ≤ τ, Ev (Reads s.r w t)) :
    ∃ d, Collar j d ∧ Ev (Lit τ w d) := by
  obtain ⟨r, rp, clear⟩ := hs.force.clear
  obtain ⟨d, dp, codes⟩ := hs.ground.codes_near hs.sound r rp
  have he := ev_ticks_le hr
  obtain ⟨radius, hsd, hc⟩ := hs.ground.collar dp
  refine ⟨radius, hc, ?_⟩
  evt [clear, he, hw.shape, (hw.score hs.ground).card] with clear he shape card
  intro x hx hx'
  refine sample_cold w.ink (fun _ _ => shape.smooth _ _ hx'.1) (fun _ _ => shape.inkOK.2 _)
    (card.pedal_port hx'.1.1.1) ?_
  intro t ht
  rw [he t ht]
  filter_upwards [(shore_open radius).mem_nhds hx] with y hy
  have le : ‖j.D.rel y‖ ≤ d := by
    rw [Wedge.Drum.rel, hs.ground.deck.sound.center]
    exact le_of_lt (lt_of_lt_of_le hy hsd)
  rw [codes _ shape.neat _ clear t y le, tc, port_plot]

end Track.Fits

/-! ### Warm unit-cost events and cold centers -/

namespace Stem.Point

open Gauge
variable {x : ℋ Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (Pt → E)} {r : ℝ}

structure Warm (j : Job c) (G : Gauge) (x : ℋ Pt) : Prop extends Point j x where
  mild : G.Dom (1 : ℋ ℝ) (j.ρ x)

section
open scoped Dominance
variable (p : Warm j G x)
include p

lemma Warm.weight (r : ℝ) :
    G.Dom (j.ρ x ^ r) 1 ∧ G.Dom (1 : ℋ ℝ) (j.ρ x ^ r) := by
  constructor <;> dominance only [p.pos, p.small, p.mild]

lemma Warm.cost (i : Fin 4) : G.Dom (j.cost x i) 1 := by
  simp only [j.cost_rpow]
  exact (p.weight _).1

lemma Warm.unit :
    G.Sym ⊤ f x (j.cost x) (j.ρ x ^ r) ↔ UnitSym G f x :=
  ⟨fun h => (h.mono (p.weight r).1).cost p.cost,
   fun h => (h.mono (p.weight r).2).cost p.toPoint.unit⟩

end

/-- Estimate either with unit cost or at a center. -/
lemma warm_cold [c.Ready] (p : Point j x)
    (warm : Warm j G x → UnitSym G f x)
    (cold : ∀ z : Center j G, z.Active → @z.y = @x → G.Sym ⊤ f z.y z.cost (z.d ^ r)) :
    G.Sym ⊤ f x (j.cost x) (j.ρ x ^ r) := by
  by_cases h : G.Dom (1 : ℋ ℝ) (j.ρ x)
  · have u : Warm j G x := ⟨p, h⟩
    exact u.unit.mpr (warm u)
  have hs : strip j x := by
    by_contra hn
    exact h (Dom.refl.congr_right ((plain hn).mono fun h => h.1.symm))
  obtain ⟨z, e, ha⟩ := p.ground.center (p.band hs) h
  obtain rfl := funext @e
  exact (Center.costs ha).mpr (cold z ha rfl)

end Stem.Point

namespace World.Show
variable {w : ℋ (World j)} (h : Show v pin τ G I w)
include h

lemma scene : Scene v :=
  Ev.const_iff.mp (h.ticket.mono fun t => t.toScene)

lemma tame [c.Ready] {x : ℋ Pt} (hx : Ev (x ∈ v.exterior ∧ x 0 ∈ I))
    (p : Stem.Point.Warm j G x) :
    Panel.Tame G w.extPanel x τ :=
  have ha := hx.mono fun m => And.intro m.1.1 m.2
  ⟨fun a _ =>
     (smooth_metric_deck (j := j) p.ground.deck (h.sustain.tame a.tick).metric ha).cost p.cost,
   fun _ _ => h.ink _ x ha, fun _ _ => (h.phase _ x hx).cost p.cost,
   fun a _ => p.unit.mp (h.amp a x hx)⟩

lemma mast {z : Center j G} (ha : z.Active) (ht : Ev (z.t ∈ I)) : Mast z I w.log τ :=
  ⟨h.sustain, ha, ht⟩

end World.Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
