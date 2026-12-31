module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Ignite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Reef.Loom

/-!
# Playing through-focus games

We use the engine of `Polar.Local.Loom` to play interior strategies.
Like the steps in the engine, these are all ordinary operators, with
validity at the level of a hyper-family — so available to be used
repeatedly or in ensembles.

* `script`: our strategies in the different modes of stages A and B.
  In each game we produce a ticket while reporting to and taking input
  from the overlap.
* `Entry.acts`: plays work given appropriate bill matching overlap
  radar. In stage A the pin mode is where we identify pressure feedback
  on the mean wave equation (`Entry.pinned`).
* `splice_of`: engine bill indeed matches the radar, for overlap views
  by restriction.
* `play_ok`: complete strategy for each stage (including C) works from
  the interior invariant `Run`.
* `API.make`: gives Through.API, both building nonlinear expansions
  (including mixing and launch) and responding to them.

See PRS III.E (particularly the pinned corrections and phase shifts).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Shop Stab.Laser.Polar.Reef Games
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Stab.Laser.Polar.Reef.Cove hiding diamond

def bedOf (K : ℝ) (q : Inlet) : Bed := ⟨q.c, K, q.spread⟩
def inset (u v : ℝ) := (u + v) / 2

/-! ## Strategy

At stage A use diamond sizes D > U > I > T (D where we
fetch the bill, U for the shim and phase construction, I for the
pinned wave, T the output). The increments work for any such choice.
The diamond used for the phase solve is large enough for regularity
control and vertex analysis even if a delivery only satisfies the
mean equation on T.
-/

section

variable (q : Inlet)

/-- Mean drive in Eulerian coordinates. -/
def driveMean (a : ThroughSource) : MeanFn :=
  a.F ∘ q.c.toChart

/-- The singular shim in Eulerian coordinates. -/
def veil (a : ThroughSource) : MeanFn :=
  a.v ∘ q.c.toChart

variable (U : ℝ) (R : Res)

open Classical in
def provision (a : ThroughSource) : PhaseFn :=
  if R = 0 then 0 else tack q U .back (R.1 .back) (veil q a)

def total (a : ThroughSource) (w p : MeanFn) :=
  veil q a + (w + p)

/-- Phase correction before marking. -/
def reset (a : ThroughSource) (w p : MeanFn) : Phases :=
  fun s => tack q U s (R.1 s) (total q a w p)

def fill (a : ThroughSource) (w p : MeanFn) (ψ : Phases) : OrderForm where
  g := w ∘ q.c.chart
  v := a.v + p ∘ q.c.chart
  ψ := ψ

def freeForm (a : ThroughSource) (w : MeanFn) : OrderForm :=
  fill q a w 0 (reset q U R a w 0)

def mark (a : ThroughSource) (z : Delivery) :=
  tackAim q (reset q U R a z.w z.pole .back) z.ψ

def pinForm (a : ThroughSource) (z : Delivery) : OrderForm :=
  fill q a z.w z.pole fun s =>
    turn q s (reset q U R a z.w z.pole s) (mark q U R a z)

def outputPhase (m : OrderForm) (s : Half) :=
  q.c.phaseE (m.ψ s)

/-- Driven wave correction at stage B given incoming wave B.
Its outgoing part does not depend on B. -/
def passage (q : Inlet) (D : ℝ) (n : ℕ) (R : Res) (B : WaveFn) : Half → WaveFn
  | .back => accept q D n (-wobble .back R) B
  | .out => q.c.send D n (-wobble .out R)

end

open Classical in
def chooseShim [Spindle] (K : ℝ) (q : Inlet) (D U : ℝ) (R : Res) : ThroughSource :=
  if R = 0 then ⟨0, 0⟩ else Spindle.shim (bedOf K q) false D U R

def script [Spindle] (K : ℝ) (q : Inlet) (D U I : ℝ) (n : ℕ)
    (X : Story) (R : Res) (a : ThroughSource) : IScript State :=
  let pin (z : Delivery) := Spindle.pin (bedOf K q) U I n X (pinForm q U R a z)
  { f := driveMean q a
    freeBack := fun w => outputPhase q (freeForm q U R a w) .back
    freeOut := fun w => outputPhase q (freeForm q U R a w) .out
    free := fun w => Spindle.free n (freeForm q U R a w)
    ψp := q.c.phaseE (provision q U R a)
    pinOut := fun z => outputPhase q (pinForm q U R a z) .out
    emits := fun z r => shine q ((pin z).B r)
    pin := fun z => (pin z).D
    driveOut := fun B => q.c.waveE (passage q D n R B .out)
    drive := fun B => Spindle.driven n (passage q D n R B)
    idle := 0
    serveOut := 0
    serve := 0 }

/-! ## Target -/

/-- Agreement of an engine bill with radar at one log sample. -/
structure Splice (h : Harbor) (T : ℝ) (S : Hy View) (R : Hy Res) : Prop where
  mean : Ev (∀ x ∈ h.q.overlap T, S.1 x = charge R (h.q.c.toChart x))
  phase (s : Half) : Ev (∀ x ∈ laneRegion h.q T s, S.2.1 x = R.1 s (h.q.c.toChart x))
  wave (s : Half) : Ev (∀ z : V 4 × ℝ, z.1 ∈ laneRegion h.q T s →
    S.2.2 z = h.q.c.waveE (wobble s R) z)

def score (h : Harbor) (T : ℝ) (k : Kind) (n : ℕ) (s : Stage) (X : Hy Story)
    (R : Hy Res) : IWin State :=
  fun δ u => h.pier.Ticket T k n s X R δ ∧ Seen h T (fun b => view h.q (δ b)) u

/-- Entering a log sample game in stage A or B. -/
structure Entry (h : Harbor) (l : Hy Lamp) (d : Hy Gain) (D U I T : ℝ)
    (k : Kind) (n : ℕ) (s : Stage) (X : Hy Story) (S : Hy View) (R : Hy Res) : Prop where
  fire : Fire h l d
  outer : Tighten h.L D U
  mid : Tighten h.L U I
  inner : Tighten h.L I T
  row : 2 ≤ n
  canvas : h.pier.Fit D 2 X
  pin : k = .pin → 4 ≤ n ∧ h.pier.Built D (n + 1) (l.flame h.q d) X
  quote : h.pier.Quote D k n s (l.flame h.q d) R
  splice : Splice h T S R

/-- Conditions for the shim. Use zero whenever this bill sample is zero;
this is the case in the special test. -/
structure Offer (h : Harbor) (U : ℝ) (special : Prop) (R : Hy Res) (a : Hy ThroughSource) :
    Prop extends h.pier.Shim h.ω.sub U R a where
  blank : Ev (R = 0 → a = ⟨0, 0⟩)
  special : special → Ev (R = 0)

/-- The mean step with a regular solution plus pole, with possible
emission, for reuse in the free and pinned cases. -/
structure Return (h : Harbor) (U T : ℝ) (a : Hy ThroughSource)
    (w p M : Hy MeanFn) : Prop where
  clear : Clear h.ω.sub U (w ∘ h.q.c.chart)
  halo : Halo h.ω.sub U (p ∘ h.q.c.chart)
  eqn : Ev (∀ z, punct T z →
    h.q.c.mean (w + p) (h.q.c.chart z) = a.F z + M (h.q.c.chart z))

section Steps
open scoped Ultra.Grow
variable {h : Harbor} {l : Hy Lamp} {d : Hy Gain} {D U I T : ℝ}
  {k : Kind} {n : ℕ} {s : Stage} {X : Hy Story} {S : Hy View} {R : Hy Res}
  {special : Prop} {a : Hy ThroughSource}

/-! ## Projecting what the engine sees -/

lemma seen_view (g : h.Core) (ht : h.Range T) {x y : Hy Story}
    (e : h.pier.Seen T x y) :
    Seen h T (fun b => view h.q (x b)) (fun b => view h.q (y b)) := by
  have c : Ev (∀ p ∈ h.q.overlap T, ∀ b, bOK h.ω.a b →
      (view h.q (x b)).1 p = (view h.q (y b)).1 p ∧
      ∀ θ, (view h.q (x b)).2.2 (p, θ) = (view h.q (y b)).2.2 (p, θ)) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun m => ?_
    have w : Watch h T p := ⟨g, ht, m⟩
    filter_upwards [e.mean _ w.dz w.away, e.wave _ w.dz w.away] with i u v b hb
    exact ⟨u _ hb, v _ hb⟩
  have l : Ev (∀ p ∈ h.q.overlap T, ∀ j, p ∈ h.q.lane j 10 → ∀ b, bOK h.ω.a b →
      (view h.q (x b)).2.1 p = (view h.q (y b)).2.1 p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun m =>
      eventually_all.mpr fun j => ev_imp.mpr fun hj => ?_
    have w : Watch h T p := ⟨g, ht, m⟩
    exact (e.phase _ w.dz (fun n => near_zero_iff.mp n (w.radius hj))).mono fun u b hb => u b hb _
  have a : Ev (h.ω.a ≤ 1) := by ugrow [h.ω.a_sub]
  filter_upwards [c, l, a] with i c l a b hb
  have ok : bOK h.ω.a b := ⟨hb.1, le_min hb.2 (hb.2.trans a)⟩
  exact ⟨fun _ m => (c _ m b ok).1, fun _ ⟨m, j, z⟩ => l _ m j z b ok,
    fun z m => (c _ m b ok).2 z.2⟩

lemma song_view (q : Inlet) (v : WaveFn) (b : ℝ) :
    view q (note n (song v) b) = waveMove n (q.c.waveE v) b := by
  rw [note, map_smul]
  change _ • ((0, 0, q.c.waveE v) : View) = _
  simp only [Prod.smul_mk, smul_zero, waveMove]

lemma replay_view (q : Inlet) (B : ℝ → Screen) (b : ℝ) :
    view q (q.c.replay n B b) = waveMove n (shine q (B (Real.log b))) b :=
  song_view q _ b

lemma outer_view (g : h.Core) {e : Hy PhaseFn} {m : Hy OrderForm} {w : Hy MeanFn}
    (u : Ev (Set.EqOn (m.u ∘ h.q.c.toChart) w (h.q.overlap T)))
    (v : Ev (Set.EqOn (outputPhase h.q m .back) e (laneRegion h.q T .back))) :
    Seen h T (fun b => view h.q (outerMean n m b))
      (meanMove h.q n w e (outputPhase h.q m .out)) := by
  filter_upwards [u, v, g.core] with i u v c b _
  rw [outerMean, note, map_smul]
  have a : meanMove h.q n w e (outputPhase h.q m .out) b =
      b ^ n • ((w, combine h.q e (outputPhase h.q m .out), 0) : View) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero]; rfl
  rw [a]
  apply Games.Face.smul
  refine ⟨u, ?_, fun _ _ => rfl⟩
  rintro p ⟨m', j, lane⟩
  change outputPhase h.q m (leg h.q p) p = combine h.q _ _ p
  rw [combine, leg_eq c lane]
  cases j with
  | back => exact v ⟨m', lane⟩
  | out => rfl

lemma pin_view {e : Hy PhaseFn} {m : Hy OrderForm} {w : Hy MeanFn}
    (v : Seen h T (fun b => view h.q (outerMean n m b))
      (meanMove h.q n w e (outputPhase h.q m .out))) (B : Hy (ℝ → Screen)) :
    Seen h T (fun b => view h.q ((outerMean n m + h.q.c.replay (n - 1) B) b))
      (pinMove h.q n w e (outputPhase h.q m .out) (fun r => shine h.q (B r))) := by
  filter_upwards [v] with i v b hb
  rw [Pi.add_apply, map_add, replay_view]
  refine Games.Face.trans ((v b hb).add (.refl _)) ?_
  simp only [meanMove, waveMove, Prod.mk_add_mk, zero_add, add_zero]
  exact .refl _

/-! ## Drive (stage B) -/

lemma tighter (g : h.Core) (t : Tighten h.L D U) : h.pier.Tighten D U :=
  ⟨⟨g.pier, t.large⟩, t.small, t.lt⟩

namespace Entry

section

variable (g : Entry h l d D U I T k n s X S R)
include g

lemma core : h.Core := g.fire.core
lemma t : h.Range T := g.inner.small
lemma u : h.Range U := g.outer.small
lemma hall : h.pier.Hall T := ⟨g.core.pier, g.t⟩
lemma tu : T < U := g.inner.lt.trans g.mid.lt
lemma td : T < D := g.tu.trans g.outer.lt

lemma slip : Ev (OrderSlip T n s R) := g.quote.slip.mono fun r => r.mono g.td.le

lemma patch (j : Half) : PatchSource h j n T D S (-wobble j R) where
  signal := by
    have w := g.quote.signal j
    refine ⟨?_, fun θ => ?_, fun z hz m => (w.support z hz m).mono ?_⟩
    · obtain ⟨b, r⟩ := w.musical
      exact ⟨b, r.mono fun r z hz => (r z hz).neg⟩
    · simp only [Pi.neg_apply, smul_neg]
      exact (w.axis θ).neg
    · intro i r θ
      rw [Pi.neg_apply, r θ, neg_zero]
  edge := by
    filter_upwards [g.splice.wave j] with i e z m
    rw [e z m, map_neg, Pi.neg_apply]

end

/-- Paying the oscillatory bill by forced transport. -/
lemma drive [Spindle] [Loom] [Transit] [Tram] [TramLite]
    (g : Entry h l d D U I T k n .b X S R) (hn : 3 ≤ n) :
    IActs h T n .drive (l.seed h.q d) special (receipt h l d) S
      (script h.ω.K h.q D U I n X R a) (score h T k n .b X R) := by
  intro B b
  let w : Hy (Half → WaveFn) := passage h.q D n R B
  have m := g.outer.large
  obtain ⟨r, e⟩ := received g.core g.t m g.td (g.patch .back) b
  have rides (j) : Rides h j n D (-wobble j R) (w j) := by
    cases j with
    | back => exact r
    | out => exact sent g.core m (g.patch _)
  have solves : Ev (h.pier.c.ClearsWave D R w) :=
    eventually_all.mpr fun j => (rides j).solves
  obtain ⟨u, v, _⟩ := Loom.driven_ticket (k := k) ⟨g.core.pier, m⟩ g.canvas hn
    g.quote.slip (fun j => (rides j).regular) solves
  refine ⟨(rides _).drives g.core g.t m g.td (g.patch _), u.mono g.td.le,
    (seen_view g.core g.t (v.mono g.td.le)).trans ?_⟩
  filter_upwards [e] with i e b _
  rw [bothWaves, song_view, map_add]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun z hz => ?_⟩
  have a : h.q.c.waveE (w .back) z = B z := e hz
  exact congrArg (fun t => b ^ n • (t + h.q.c.waveE (w .out) z)) a

lemma idle [Reduced.ReducedAPI] [Spindle] (g : Entry h l d D U I T k n s X S R)
    (hn : (s = .a ∧ Odd n) ∨ (s = .b ∧ n = 2)) :
    IActs h T n .idle (l.seed h.q d) special (receipt h l d) S
      (script h.ω.K h.q D U I n X R a) (score h T k n s X R) :=
  ⟨.zero g.hall (g.canvas.mono g.td.le) g.slip hn, Seen.of_ev (.of_forall fun _ => map_zero _)⟩

end Entry

/-! ## Mean and phase corrections -/

section

variable (q : Inlet) (a : ThroughSource) (w p : MeanFn) (ψ : Phases)

lemma fill_u : (fill q a w p ψ).u = a.v + (w + p) ∘ q.c.chart :=
  add_left_comm _ _ _

lemma fill_eq (c : q.c.Core) {x} (hx : x ∈ q.c.diamond q.c.maxT) :
    (fill q a w p ψ).u (q.c.toChart x) = total q a w p x := by
  rw [fill_u, Pi.add_apply, Function.comp_apply, c.right_inv hx]; rfl

lemma fill_bar {T z} (c : q.c.Shell T) (hz : diamond T z)
    (hv : ContDiffAt ℝ ∞ a.v z) (hw : ContDiffAt ℝ ∞ ((w + p) ∘ q.c.chart) z) :
    q.c.bar (fill q a w p ψ).u z = q.c.bar a.v z + q.c.mean (w + p) (q.c.chart z) := by
  have cd := c.core.toChart_cd (c.zone hz)
  rw [← c.left hz] at hv hw
  have e : ((w + p) ∘ q.c.chart) ∘ q.c.toChart =ᶠ[𝓝 (q.c.chart z)] w + p := by
    filter_upwards [(c.core.diamond_open le_rfl).mem_nhds (c.zone hz)] with y hy
    rw [Function.comp_apply, Function.comp_apply, c.core.right_inv hy]
  rw [fill_u, bar, bar, mean, mean, mean,
    ← LC.resid_add, ← j2_congr e, ← jet_add (hv.comp _ cd) (hw.comp _ cd)]
  rfl

end

lemma clear_pull {p : Pier} {b : Budget} {w : Hy MeanFn} (g : p.Hall U)
    (r : TameOn b (p.c.diamond (15 * p.L)) w) : Clear b U (w ∘ p.c.chart) :=
  fun _ hz => ((g.chart_jet hz).mono_budget b.base_le).comp_left (r _ (g.chart hz))

lemma halo_add {b : Budget} {v w : Hy MeanFn} (r : Halo b U v) (s : Halo b U w) :
    Halo b U (v + w) where
  axis := r.axis.add s.axis
  gone _ hz n := by
    filter_upwards [r.gone _ hz n, s.gone _ hz n] with i e f
    rw [Pi.add_apply, e, f, add_zero]

lemma halo_zero {b : Budget} {v : Hy MeanFn} (z : Ev (v = 0)) : Halo b U v where
  axis := Axis.zero.congr (z.mono fun e => by rw [e]; intros; rfl)
  gone _ _ _ := z.mono fun e => by rw [e]; rfl

lemma sail_congr {j : Half} {r ψ ψ' : Hy PhaseFn} {v v' : Hy MeanFn}
    (g : Sail h U j r v 0 ψ) (e : Ev (v' = v)) (s : Ev (ψ' = ψ)) :
    Sail h U j r v' 0 ψ' where
  axis := g.axis.congr (s.mono fun s => by rw [s]; intros; rfl)
  tip := g.tip.congr (s.mono fun s => by rw [s]; intros; rfl)
  runs := by filter_upwards [g.runs, e, s] with i r e s; rwa [e, s]

lemma shim_congr {b : Hy ThroughSource} (r : h.pier.Shim h.ω.sub U R b)
    (e : Ev (a = b)) : h.pier.Shim h.ω.sub U R a where
  clear z hz := (r.clear z hz).congr (e.mono fun e => (congrArg ThroughSource.F e).eventuallyEq)
  halo :=
    ⟨r.halo.axis.congr (e.mono fun e => by rw [e]; intros; rfl), fun z hz n => by
      filter_upwards [r.halo.gone z hz n, e] with i r e; rwa [e]⟩
  add := by filter_upwards [r.add, e] with i r e; rwa [e]
  away z hz n := by filter_upwards [r.away z hz n, e] with i r e; rwa [e]

lemma shim_zero (hz : Ev (R = 0)) :
    h.pier.Shim h.ω.sub U R ⟨0, 0⟩ where
  clear _ _ := .zero
  halo := halo_zero (.of_forall rfl)
  add := by
    filter_upwards [hz] with i hz z _
    have e : charge R z = 0 := by rw [hz]; exact circleMean_zero
    rw [e, neg_zero, bar, mean]
    change (h.pier.c.lc _).resid (j2 0 _) + 0 = _
    rw [add_zero, jet_zero]
    exact map_zero (LC.residL _ _ (h.pier.c.lc _))
  away z _ _ := by
    filter_upwards [hz] with i hz
    have e : charge R z = 0 := by rw [hz]; exact circleMean_zero
    rw [e, neg_zero]
    rfl

lemma Offer.make [Spindle]
    (r : h.pier.Shim h.ω.sub U R (Spindle.shim h.pier.bed false D U R))
    (s : special → Ev (R = 0)) :
    Offer h U special R (chooseShim h.ω.K h.q D U R) := by
  refine ⟨?_, .of_forall (fun e => ite_eq_left e), s⟩
  by_cases z : Ev (R = 0)
  · exact shim_congr (shim_zero z) (z.mono fun e => ite_eq_left e)
  · exact shim_congr r ((ev_not.mpr z).mono fun e => ite_eq_right e)

lemma Offer.special_case (o : Offer h U special R a) (s : special) :
    Ev (driveMean h.q a = 0 ∧ h.q.c.phaseE (provision h.q U R a) = 0) := by
  filter_upwards [o.blank, o.special s] with i b e
  rw [provision, ite_eq_left e, b e, map_zero]
  exact ⟨rfl, rfl⟩

/-- Specifications achieved by either type of order in the mean step. -/
structure Paid (h : Harbor) (U T : ℝ) (S : Hy View) (R : Hy Res)
    (w M : Hy MeanFn) (y : Hy SkyFace) (m : Hy OrderForm) : Prop where
  order : h.pier.InOrder U y m
  clears : Ev (h.q.c.ClearsPhase T R m)
  bar : Ev (∀ z, punct T z → h.q.c.bar m.u z = -charge R z + M (h.q.c.chart z))
  edge (j) : PhaseAt h T S j w (outputPhase h.q m j)
  mean : Ev (Set.EqOn (m.u ∘ h.q.c.toChart) w (h.q.overlap T))

namespace Entry

section

variable (g : Entry h l d D U I T k n .a X S R)
include g

lemma hallU : h.pier.Hall U := ⟨g.core.pier, g.u⟩

lemma shell : Ev (h.q.c.Shell U) := g.hallU.shell

lemma free_return {w : Hy MeanFn} (r : SendG h T (driveMean h.q a) w) :
    Return h U T a w 0 0 where
  clear := clear_pull g.hallU r.regular
  halo := halo_zero (.of_forall rfl)
  eqn := by
    filter_upwards [g.shell, r.eqn] with i c e z hz
    rw [add_zero, e _ ⟨_, hz.1, rfl⟩, driveMean, Function.comp_apply, c.left (hz.1.mono g.tu.le),
      Pi.zero_apply, add_zero]

lemma visit_return {w p : Hy MeanFn} {Z : Hy Density}
    (r : Payload.Visit h T l.δ l.width (driveMean h.q a) w p Z) :
    Return h U T a w p (h.q.emission Z) where
  clear := clear_pull g.hallU r.regular
  halo := by
    refine ⟨r.axis.mono g.u.2.le, fun z hz away => ?_⟩
    by_contra b
    apply away
    refine (r.tiny _ (ev_not.mpr b)).congr ?_
    filter_upwards [g.shell, hz] with i c m using c.left m
  eqn := by
    filter_upwards [g.shell, r.eqn] with i c e z hz
    have m := c.left (hz.1.mono g.tu.le)
    have v : sp (h.q.c.toChart (h.q.c.chart z)) ≠ 0 := by rw [m]; exact rad_pos_iff.mp hz.2
    rw [e _ ⟨_, hz.1, rfl⟩ v, driveMean, Function.comp_apply, m]

lemma gone {v : Hy MeanFn} (r : Halo h.ω.sub U v) :
    Ev (∀ x ∈ h.q.overlap T, v (h.q.c.toChart x) = 0) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have w : Watch h T x := ⟨g.core, g.t, hx⟩
  exact r.gone _ (w.dz.mono fun m => m.mono g.tu.le) w.away

lemma maximal : Ev (h.q.overlap T ⊆ h.q.c.diamond h.q.c.maxT) := by
  filter_upwards [g.shell] with i c x hx
  obtain ⟨⟨z, m, e⟩, _⟩ := hx
  exact ⟨z, c.dia (dia_mono g.tu.le m), e⟩

variable (o : Offer h U special R a)
include o

lemma send : SendF h T S (driveMean h.q a) where
  regular x hx :=
    have r : Dwells h.pier T x := ⟨g.hall, hx⟩
    r.maploc.comp_left (o.clear _ (r.dZ.mono fun m => m.mono g.tu.le))
  edge := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have w : Watch h T x := ⟨g.core, g.t, hx⟩
    filter_upwards [hx, g.splice.mean, o.away _ (w.dz.mono fun m => m.mono g.tu.le) w.away]
      with i m e t
    rw [e x m]
    exact t

lemma axis : Axis h.ω.sub U (veil h.q a ∘ h.q.c.chart) := by
  refine o.halo.axis.congr ?_
  filter_upwards [g.shell] with i c z hz
  rw [Function.comp_apply, veil, Function.comp_apply, c.left hz.1]

omit o in
lemma sails [Passages] (j : Half) {v : Hy MeanFn}
    (hv : Axis h.ω.sub U (v ∘ h.q.c.chart)) :
    Sail h U j (R.1 j) v 0 (tack h.q U j (R.1 j) v) :=
  Sail.tack_of g.core g.u ((g.quote.phase j).mono g.outer.lt.le)
    (g.core.pier.axis_h g.u j hv)

lemma provides [Passages] :
    Sail h U .back (R.1 .back) (veil h.q a) 0 (provision h.q U R a) := by
  by_cases z : Ev (R = 0)
  · refine sail_congr (.zero ?_) ?_ (z.mono fun e => ite_eq_left e)
    · filter_upwards [z] with i e; rw [e]; intros; rfl
    · filter_upwards [o.blank, z] with i b e; rw [b e]; rfl
  exact sail_congr (g.sails _ (g.axis o)) (.of_forall rfl) ((ev_not.mpr z).mono fun e => ite_eq_right e)

lemma provision_edge [Passages] :
    PhaseAt h T S .back 0 (h.q.c.phaseE (provision h.q U R a)) := by
  refine (g.provides o).edge g.core g.u g.t g.tu (g.splice.phase _) ?_
  exact (g.gone o.halo).mono fun m _ p => m _ p

variable {w p M : Hy MeanFn} (r : Return h U T a w p M)
include r

omit g o in
lemma both_axis : Axis h.ω.sub U ((w + p) ∘ h.q.c.chart) :=
  (Axis.of_tame r.clear).add r.halo.axis

lemma reset_sails [Passages] (j : Half) :
    Sail h U j (R.1 j) (total h.q a w p) 0 (reset h.q U R a w p j) :=
  g.sails j ((g.axis o).add (both_axis r))

lemma total_edge : Ev (Set.EqOn (total h.q a w p) w (h.q.overlap T)) := by
  filter_upwards [g.shell, g.maximal, g.gone o.halo, g.gone r.halo] with i c m e f x hx
  specialize f x hx
  rw [Function.comp_apply, c.core.right_inv (m hx)] at f
  rw [total, Pi.add_apply, veil, Function.comp_apply, e x hx, zero_add, Pi.add_apply, f, add_zero]

/-- Order requirements from a mean return and through-origin phase
solution, possibly with marking. Gives the mean equation
with the returned emission; checking consistency comes later. -/
lemma pays [Passages] {ψ : Hy Phases} {y : Hy SkyFace}
    (hy : DomeTame h.ω.sub U y)
    (hs : ∀ j, Sail h U j (R.1 j) (total h.q a w p) y (ψ j)) :
    Paid h U T S R w M y (fill h.q a w p ψ) where
  order := ⟨r.clear, halo_add o.halo r.halo, hy, fun j => (hs j).tip⟩
  clears := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [g.shell, (hs j).runs] with i c e z hz
    rw [eikOp, h_eq, Function.comp_apply, fill_eq _ _ _ _ _ c.core (c.zone (hz.1.mono g.tu.le))]
    exact e z (hz.mono g.tu.le)
  bar := by
    filter_upwards [g.shell, o.halo.axis.smooth, (both_axis r).smooth, r.eqn, o.add]
      with i c u v e f z hz
    have m := hz.mono g.tu.le
    rw [fill_bar _ _ _ _ _ c m.1 (u z m) (v z m), e z hz, ← add_assoc]
    exact congrArg (· + _) (f z m)
  edge j := (hs j).edge g.core g.u g.t g.tu (g.splice.phase _) (g.total_edge o r)
  mean := by
    filter_upwards [g.shell, g.maximal, g.total_edge o r] with i c m e x hx
    rw [Function.comp_apply, fill_eq _ _ _ _ _ c.core (m hx)]
    exact e hx

end

/-! ## Free mode -/

lemma order_down {p : Pier} {m : Hy OrderForm} {y : Hy SkyFace} (r : p.InOrder U y m)
    (le : T ≤ U) : p.InOrder T y m where
  clear z hz := r.clear z (hz.mono fun a => a.mono le)
  halo := ⟨r.halo.axis.mono le, fun z hz => r.halo.gone z (hz.mono fun a => a.mono le)⟩
  face u hu := r.face u (hu.mono fun a => ⟨a.1.trans_le le, a.2⟩)
  phase j := (r.phase j).mono le

lemma free [Spindle] [Loom] [Passages]
    (g : Entry h l d D U I T k n .a X S R) (even : Even n)
    (o : Offer h U special R a) :
    IActs h T n .free (l.seed h.q d) special (receipt h l d) S
      (script h.ω.K h.q D U I n X R a) (score h T k n .a X R) := by
  refine ⟨g.send o, fun w hw => ?_⟩
  let m : Hy OrderForm := freeForm h.q U R a w
  have r := g.free_return hw
  have p : Paid h U T S R w 0 0 m :=
    g.pays o r (fun _ _ => .zero) (g.reset_sails o r)
  have b : Ev (h.q.c.ClearsMean T R m) := by
    filter_upwards [p.bar] with i b z hz
    rw [b z hz, Pi.zero_apply, add_zero]
  obtain ⟨t, v, _⟩ := Loom.free_ticket (k := k) g.hall (g.canvas.mono g.td.le) g.row even
    g.slip (order_down p.order g.tu.le) p.clears b
  exact ⟨p.edge _, p.edge _, t, (seen_view g.core g.t v).trans
    (outer_view g.core p.mean (.of_forall (fun _ => rfl)))⟩

end Entry

/-! ## Pin mode -/

lemma strong_cap {j v} (h : 1 / 2 < aim j v) : cap j v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

lemma tested_reads {q : Inlet} {l : Lamp} {d : Gain} {y : SkyFace} {b : Screen}
    (t : q.c.Tested I (l.flame q d) y b) (le : T ≤ I) :
    Reads q l d T y b := by
  intro r hr
  obtain ⟨_, u⟩ := t r (hr.trans_le le)
  refine ⟨_, _, u, fun v hv e => ?_⟩
  change cap .out v * y (r, v) = _
  rw [strong_cap, one_mul]
  rw [aim, dir, hv, inv_one, one_smul, Half.sign, one_mul]
  exact lt_trans (by norm_num : (1 : ℝ) / 2 < 0.99) e

namespace Entry

/-- Specification including the pinned intensity feedback. -/
structure Filled (h : Harbor) (l : Hy Lamp) (d : Hy Gain) (U T : ℝ) (S : Hy View) (R : Hy Res)
    (z : Hy Delivery) (y : Hy SkyFace) (m : Hy OrderForm) : Prop
    extends Paid h U T S R z.w (h.q.emission z.z) y m where
  back : Ev (Set.EqOn (outputPhase h.q m .back) z.ψ (laneRegion h.q T .back))
  ordered : Ev (Ordered l d y z.z)

section

variable (g : Entry h l d D U I T .pin n .a X S R) {z : Hy Delivery}
include g

/-- Mark the dome to cancel the mismatch with the pinned incoming phase.
By integrating the transport from the vertex to the seam (`Sail.short`),
the marking agrees with the input in the device law. -/
lemma marked [Tram] [TramLite] [Passages] (o : Offer h U special R a)
    (recv : receipt h l d T (driveMean h.q a) (h.q.c.phaseE (provision h.q U R a)) z)
    (incoming : PhaseAt h T S .back z.w z.ψ) :
    Filled h l d U T S R z (mark h.q U R a z) (pinForm h.q U R a z) := by
  obtain ⟨v, e⟩ := recv
  have r := g.visit_return v
  have reset := g.reset_sails o r
  obtain ⟨hy, diff, hit⟩ := hits g.core g.t g.u (reset .back).axis incoming.regular
  have p := g.pays o r hy (fun j => (reset j).turns g.core g.u hy)
  have s := (g.provides o).short g.core g.u (reset .back)
  exact ⟨p, phases_agree g.core g.t (p.edge .back) incoming hit,
    g.fire.ordered v.edible e diff s⟩

variable [Flint.API] [Quart.Theory] [Transit]

lemma pressure {y : Hy SkyFace} {m : Hy OrderForm} {b : Hy Screen}
    (v : Filled h l d U T S R z y m) (r : Ev (Reads h.q l d T y b))
    (s : h.pier.ScreenOK h.ω.sub I 3 b) :
    Ev (h.q.c.ClearsPressure T (l.flame h.q d) R m b) := by
  filter_upwards [v.bar, g.fire.pressure g.t v.ordered r (s.mono g.inner.lt.le)]
    with i e p x hx
  obtain ⟨c, a⟩ := p x hx
  rw [e x hx, a]
  exact ⟨c, rfl⟩

/-- Match the returned density to the quartic cost on each ray, producing
a ticket and returning the pressure also at the edge. -/
lemma pinned [Spindle] [Loom] [Tram] [TramLite] [Passages] (even : Even n)
    (o : Offer h U special R a) :
    IActs h T n .pin (l.seed h.q d) special (receipt h l d) S
      (script h.ω.K h.q D U I n X R a) (score h T .pin n .a X R) := by
  refine ⟨g.send o, g.provision_edge o, o.special_case, fun z recv incoming => ?_⟩
  let y : Hy SkyFace := mark h.q U R a z
  let m : Hy OrderForm := pinForm h.q U R a z
  let msg : Hy Message := Spindle.pin h.pier.bed U I n X m
  have v : Filled h l d U T S R z y m := g.marked o recv incoming
  -- First obtain the engine's conditional increment and probe tests.
  -- Then match the cost (pressure), thereby validating the ticket.
  obtain ⟨hn, b⟩ := g.pin rfl
  obtain ⟨p, _⟩ := Loom.pin_ticket (tighter g.core g.mid) (b.mono g.outer.lt.le) hn even v.order
  have le := g.inner.lt.le
  have reads (j : ℝ) : Ev (Reads h.q l d T y (msg.B j)) :=
    (p.tested j).mono fun t => tested_reads t le
  have screens := p.shower.screen
  exact ⟨v.edge .out,
    g.fire.emits g.t g.inner.large g.inner.lt v.ordered reads screens p.shower.poly,
    p.ticket g.t le g.slip v.clears (fun j => g.pressure v (reads j) (screens j)),
    (seen_view g.core g.t (p.seen.mono le)).trans
      (pin_view (outer_view g.core v.mean v.back) msg.B)⟩

end

/-- Deterministic local performance at stages A, B, for one log sample
with a consistent bill. Stage C plays directly from a final correction
in the engine. -/
theorem acts [Spindle] [Loom] [Flint.API] [Quart.Theory] [Transit] [Tram] [TramLite] [Passages]
    [Reduced.ReducedAPI] (g : Entry h l d D U I T k n s X S R)
    (hs : s ≠ .c) (offer : s = .a → Offer h U special R a) :
    IActs h T n (Games.mode k n s) (l.seed h.q d) special (receipt h l d) S
      (script h.ω.K h.q D U I n X R a) (score h T k n s X R) := by
  cases s with
  | a =>
    rw [Games.mode]
    split_ifs with e b
    · subst k
      exact g.pinned e (offer rfl)
    · exact g.free e (offer rfl)
    · exact g.idle (.inl ⟨rfl, Nat.not_even_iff_odd.mp e⟩)
  | b =>
    rw [Games.mode]
    split_ifs with e
    · exact g.idle (.inr ⟨rfl, e⟩)
    · exact g.drive (lt_of_le_of_ne g.row (Ne.symm e))
  | c => exact (hs rfl).elim

end Entry

end Steps

/-! ## Plans for the games

For the first two stages there is one ticket at each log value. The
increment is used after logmix. In the last stage instead we already
have the (core) increment; only its trace needs mixing.
-/

section

variable {M R : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup R] [Module ℝ R]

def logDegree (p : ℝ → M) : ℕ := sInf { n | P1 n p }

lemma logDegree_const {p : Hy (ℝ → M)} (h : ∃ d : ℕ, Ev (P1 d p)) :
    ∃ d : ℕ, Ev (logDegree p = d) := by
  obtain ⟨D, h⟩ := h
  by_contra! b
  have e : Ev (∀ i : Fin (D + 1), logDegree p ≠ i.val) :=
    eventually_all.mpr fun i => ev_not.mpr (b i)
  obtain ⟨i, h, e⟩ := Filter.Eventually.exists (h.and e)
  let := i
  have l : logDegree p ≤ D := Nat.sInf_le h
  exact e ⟨_, Nat.lt_succ_iff.mpr l⟩ rfl

lemma logDegree_spec {p : Hy (ℝ → M)} (h : ∃ d : ℕ, Ev (P1 d p))
    {D : ℕ} (hd : Ev (logDegree p ≤ D)) : Ev (P1 D p) := by
  obtain ⟨d, h⟩ := h
  filter_upwards [h, hd] with i h hd
  have : P1 (logDegree p) p := Nat.sInf_mem (s := {n | P1 n p}) ⟨d, h⟩
  exact this.mono hd

variable {h : Harbor} {π : Hy (R →ₗ[ℝ] View)} {T : ℝ} {k : Kind} {n : ℕ} {s : Stage}
  {F : Hy MeanFn} {W : Hy WaveFn} {special : Prop} {ρ : Receipt} {bg x : Hist R}
  {wins : Hist R → Prop}

def byPlay (p : ℝ → M) (i : ℝ → IScript R) : IPlan R :=
  ⟨logDegree p, i⟩

/-- Use log plans of degree adapted to the bill. Play at sufficient
samples, then interpolate the successful increments (`mix`). -/
lemma plays_of {p : Hy (ℝ → M)} {i : Hy (ℝ → IScript R)}
    (hp : ∃ d : ℕ, Ev (P1 d p)) (ticket : ℝ → Hist R → Prop)
    (mix : ∀ D : ℕ, Ev (P1 D p) →
      ∀ δ : Fin (D + 1) → Hist R, (∀ j, ticket j.val (δ j)) →
        ∀ Δ : Hist R, Ev (Δ = logmix fun j => δ j) → wins Δ)
    (acts : ∀ ℓ, IActs h T n (Games.mode k n s) W special ρ
      (radar h T k F n (fun b => π (bg b)) (fun b => π (x b)) ℓ)
      (i ℓ) (fun δ u => ticket ℓ δ ∧ Seen h T (fun b => π (δ b)) u)) :
    IPlays h π T k n s F W special ρ bg x (byPlay p i) wins := by
  refine ⟨logDegree_const hp, _, acts, ?_⟩
  intro D hd δ u w Δ e
  refine ⟨mix D (logDegree_spec hp hd) δ (fun j => (w j).1) _ e,
    .trans (.of_ev ?_) (.map_logmix π (fun j => (w j).2))⟩
  filter_upwards [e] with a e b
  rw [e]

def byServe (w : ℝ → WaveFn) (Δ : ℝ → R) : IPlan R :=
  byPlay w fun ℓ => { (0 : IScript R) with serveOut := w ℓ, serve := Δ, idle := Δ }

def lineWave (n : ℕ) (b : ℝ) : WaveFn →ₗ[ℝ] View where
  toFun w := waveMove n w b
  map_add' _ _ := Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (smul_add ..))
  map_smul' t _ := Prod.ext (smul_zero t).symm (Prod.ext (smul_zero t).symm (smul_comm ..))

/-- Stage C plan. Now the increment may have a trace involving its
own log dependence. We use a game plan of degree adapted to the outgoing
polynomial, not changing the increment as we play at different log
values. Works even when there's no communication. -/
lemma plays_c {w : Hy (ℝ → WaveFn)} {Δ₀ : Hist R}
    (poly : ∃ d : ℕ, Ev (P1 d w))
    (serve : ∀ ℓ : ℝ, WaveFree h T n (w ℓ))
    (two : n = 2 → Ev (w = 0))
    (win : ∀ Δ : Hist R, Ev (Δ = Δ₀) → wins Δ)
    (seen : Seen h T (fun b => π (Δ₀ b)) (fun b => waveMove n (w (Real.log b)) b)) :
    IPlays h π T k n .c F W special ρ bg x (byServe w Δ₀) wins := by
  refine ⟨logDegree_const poly, fun ℓ δ u => Ev (δ = Δ₀ ∧ u = waveMove n (w ℓ)), fun ℓ => ?_, ?_⟩
  · rw [Games.mode]
    split_ifs with e
    · change Ev (Δ₀ = Δ₀ ∧ 0 = waveMove n (w ℓ))
      filter_upwards [two e] with a e
      refine ⟨rfl, funext fun b => ?_⟩
      rw [e, Pi.zero_apply, waveMove, Pi.zero_apply, smul_zero]
      rfl
    · exact ⟨serve _, .of_forall ⟨rfl, rfl⟩⟩
  intro D hd δ u r Δ e
  have r : Ev (∀ j, δ j = Δ₀ ∧ u j = waveMove n (w j.val)) := eventually_all.mpr r
  have d : Ev (Δ = Δ₀) := by
    filter_upwards [r, e] with i r e
    funext b
    simp only [e, logmix, fun j => (r j).1, pmix_const]
  refine ⟨win Δ d, ?_⟩
  filter_upwards [r, d, seen, logDegree_spec poly hd] with i r d t p b hb
  have v : P1 D (fun ℓ => waveMove n (w ℓ) b) := p.map (lineWave n b)
  simp only [d, logmix, fun j => (r j).2, pmix_eq v]
  exact t b hb

end

/-! ## Deterministic strategies -/

def play [Spindle] (K : ℝ) (q : Inlet) (D T : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (f : MeanFn) (bg H : Story) : IPlan State :=
  let U := inset D T
  if s = .c then
    let m := Spindle.hem (bedOf K q) D U k n f bg H
    byServe (fun r => shine q (m.B r)) m.D
  else
    let bill := Spindle.bill D n (q.c.active k f bg H)
    byPlay bill fun r =>
      script K q D U (inset U T) n (canvas k bg H) (bill r) (chooseShim K q D U (bill r))

def builder [Spindle] (K : ℝ) (q : Inlet) (l : Lamp) : IBuilder State where
  kick T d := Spindle.kick (bedOf K q) (inset (15 * q.c.L) T) T (l.flame q d)
  plan D T n s _ H := play K q D T .nonlinear n s 0 0 H

def responder [Spindle] (K : ℝ) (q : Inlet) (_ : Lamp) (_ : Gain) (k : Kind) (f : MeanFn) :
    IResponder State :=
  fun D T n s bg H => play K q D T k n s f bg H

variable {h : Harbor} {l : Hy Lamp} {d : Hy Gain} {D T : ℝ}
  {k : Kind} {n : ℕ} {s : Stage} {f : Hy MeanFn} {bg H : Hy Story}

/-! ## Radar

The observations of the overlap histories are the outer readouts on
that same set. We use `Pier.Ear.watch` against `Games.reading`. Defect
comparisons only need to hold for each sufficiently small nonzero book
parameter at that point.
-/

open Classical in
def listen (q : Inlet) (T : ℝ) (x : V 4) : Option Half :=
  if x ∈ q.aperture T then some (leg q x) else none

def showEdge (q : Inlet) (H : Story) (b : ℝ) := view q (H b)

section

variable {q : Inlet} {x : V 4} {j : Half} (g : q.Core)
include g

lemma listen_iff : listen q T x = some j ↔ x ∈ laneRegion q T j := by
  constructor
  · intro e
    rw [listen] at e
    split at e
    · rename_i hx
      obtain ⟨m, i, l⟩ := hx
      rw [leg_eq g l] at e
      cases e
      exact ⟨m, l⟩
    · contradiction
  · rintro ⟨m, l⟩
    rw [listen, ite_eq_left (show x ∈ q.aperture T from ⟨m, j, l⟩), leg_eq g l]

lemma aperture_leg (m : x ∈ q.aperture T) : x ∈ q.lane (leg q x) 10 := by
  obtain ⟨_, j, l⟩ := m
  rwa [leg_eq g l]

lemma branch_germ (l : x ∈ q.lane j 10) (u : State) :
    (view q u).2.1 =ᶠ[𝓝 x] q.c.fork j u := by
  filter_upwards [(g.lane_open _ _).mem_nhds l] with y hy
  rw [← leg_eq g hy]; rfl

lemma full_germ (l : x ∈ q.lane j 10) (u : State) :
    (full q j (view q u)).2.1 =ᶠ[𝓝 x] q.c.φ j + q.c.fork j u :=
  EventuallyEq.rfl.add (branch_germ g l u)

variable {z : V 4} (e : q.c.chart z = x) {force : MeanFn} {u v : Story}
include e

lemma ping_edge (l : x ∈ q.lane j 10) (u : State) :
    q.c.ping z j u = Key.phaseJet (full q j (view q u)) x ∧
    q.c.dPing z j u = Key.phaseJet (view q u) x := by
  rw [ping, dPing, e]
  exact ⟨Prod.ext rfl (grad_congr (full_germ g l u).symm),
    Prod.ext rfl (grad_congr (branch_germ g l u).symm)⟩

lemma scope_edge (u : State) (b θ : ℝ) :
    q.c.scope z (listen q T x) b θ u =
      waveArgs q T (b ^ 4) (q.c.param x) (full q (leg q x) (view q u)) (x, θ) ∧
    q.c.dScope z (listen q T x) θ u = waveArgs q T 0 0 (view q u) (x, θ) := by
  dsimp only [listen, scope, dScope, waveArgs]
  rw [e]
  split_ifs with m
  · have l := aperture_leg g m
    rw [jCov_congr (full_germ g l u), jCov_congr (branch_germ g l u)]
    exact ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

lemma radar_phase (w : q.c.Watch z (listen q T x) force (canvas k u v) v)
    (m : x ∈ laneRegion q T j) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), (q.c.active k force u v b).1 j z =
      phaseDefect q k (showEdge q u b) (showEdge q v b) x := by
  have a := (listen_iff g).mpr m
  by_cases h : k = .nonlinear
  · rw [canvas, ite_eq_left h] at w
    filter_upwards [w.phase j a] with b p
    rw [active, phaseDefect, ite_eq_left h, ite_eq_left h, p, (ping_edge g e m.2 _).1, leg_eq g m.2]
    rfl
  rw [canvas, ite_eq_right h] at w
  filter_upwards [w.phaseD j a] with b p
  rw [active, phaseDefect, ite_eq_right h, ite_eq_right h, p, (ping_edge g e m.2 _).1,
    (ping_edge g e m.2 _).2, leg_eq g m.2]
  rfl

lemma radar_wave (w : q.c.Watch z (listen q T x) force (canvas k u v) v) (θ : ℝ) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), (q.c.active k force u v b).2 (z, θ) =
      waveDefect q T k force b (showEdge q u b) (showEdge q v b) (x, θ) := by
  dsimp only [active, waveDefect]
  by_cases h : k = .nonlinear
  · rw [canvas, ite_eq_left h] at w
    filter_upwards [w.wave θ] with b p
    rw [ite_eq_left h, ite_eq_left h, p, (scope_edge g e ..).1]
    rfl
  rw [canvas, ite_eq_right h] at w
  filter_upwards [w.waveD θ] with b p
  rw [ite_eq_right h, ite_eq_right h, p, (scope_edge g e ..).1, (scope_edge g e _ b _).2, e]
  rfl

end

section

variable {x : Hy (V 4)} (wx : Watch h T x)
include wx

lemma ear {j : Option Half} (e : Ev (listen h.q T x = j)) :
    h.pier.Ear (h.q.c.toChart x) j := by
  cases j with
  | none =>
    apply wx.cold
    filter_upwards [wx.core.core, e, wx.mem] with i g e m j l
    rw [(listen_iff g).mpr ⟨m, l⟩] at e
    contradiction
  | some j =>
    change Ev (0 < _ ∧ 1 / 2 ≤ _)
    filter_upwards [wx.core.core, wx.core.range wx.range, e] with i g t e
    have m := (listen_iff g).mp e
    exact ⟨(lane_to_punct g t m le_rfl).1.2, (aim_lane g m.2).le⟩

variable [Reduced.ReducedAPI] (le : T ≤ D) (r : h.pier.Trial D k f bg H)
include le r

lemma hears :
    Ev (h.q.c.Watch (h.q.c.toChart x) (listen h.q T x) f (canvas k bg H) H) := by
  have w : Ev (∀ j, listen h.q T x = j →
      h.q.c.Watch (h.q.c.toChart x) j f (canvas k bg H) H) := by
    refine eventually_all.mpr fun j => ev_imp.mpr fun e => ?_
    exact ((ear wx e).watch wx.dwells.hall (r.canvas_fit.mono le)
      (r.fit.mono le).reg wx.dz wx.away).mono fun u => u f
  exact w.mono fun p => p _ rfl

variable {A : Hy DomeAmp} {B : Hy (ℝ → Res)} (u : h.pier.Bill D k n s A f bg H B) (ℓ : ℝ)
include u

lemma detects :
    Ev (let S := radar h T k f n (showEdge h.q bg) (showEdge h.q H) ℓ
        let z := h.q.c.toChart x
        S.1 x = charge (B ℓ) z ∧
          ∀ j, x ∈ laneRegion h.q T j →
          S.2.1 x = (B ℓ).1 j z ∧ ∀ θ, S.2.2 (x, θ) = wobble j (B ℓ) (z, θ)) := by
  filter_upwards [wx.mem, wx.right, wx.core.core, wx.core.range wx.range, hears wx le r, u.image,
    u.wave _ (wx.dz.mono fun m => m.mono le) wx.away] with i m e g t w p v
  let z := h.q.c.toChart x
  obtain ⟨a, b⟩ := reading_wave m (c := fun y θ => (B y).2 (z, θ))
    (fun θ => (v θ).congr (radar_wave g e w θ)) ℓ
  refine ⟨a, fun j hj => ⟨?_, fun θ => ?_⟩⟩
  · have h : punct D z := (lane_to_punct g t hj le).1
    exact reading_phase ⟨m, j, hj.2⟩ ((p.eik _ z h).congr (radar_phase g e w hj)) _ _
  · rw [wobble, strong_cap (aim_lane g hj.2), one_smul]
    exact b θ

omit wx in
lemma splice_of (g : h.Core) (ht : h.Range T) :
    Splice h T (radar h T k f n (showEdge h.q bg) (showEdge h.q H) ℓ) (B ℓ) where
  mean := ev_forall.mpr fun _ => ev_imp.mpr fun m =>
    (detects ⟨g, ht, m⟩ le r u ℓ).mono fun v => v.1
  phase j := ev_forall.mpr fun _ => ev_imp.mpr fun m => by
    filter_upwards [detects ⟨g, ht, m.mono (·.1)⟩ le r u ℓ, m] with i v m using (v.2 j m).1
  wave j := ev_forall.mpr fun z => ev_imp.mpr fun m => by
    filter_upwards [detects ⟨g, ht, m.mono (·.1)⟩ le r u ℓ, m] with i v m using (v.2 j m).2 z.2

end

/-! ## Playing all the stages -/

lemma inset_small {L : ℝ} (t : Games.Range L T) (h : T < D) (d : D ≤ 15 * L) :
    Tighten L (inset D T) T := by
  have a : T < inset D T := by unfold inset; linarith only [h]
  exact ⟨⟨t.1.trans a.le, by unfold inset; linarith only [h, d]⟩, t, a⟩

lemma inset_both {L : ℝ} (r : Tighten L D T) :
    Tighten L D (inset D T) ∧ Tighten L (inset D T) T :=
  ⟨r.left, r.right⟩

lemma trim_advance {p : Pier} {A : Hy DomeAmp} {x y : Hy Story}
    (r : p.Advance D k n s A f bg H x) (le : T ≤ D) (e : Ev (y = x)) :
    p.Advance T k n s A f bg H y :=
  ⟨(r.run.mono le).congr (e.mono fun e => by rw [e]),
    fun hk => ((r.shift hk).mono le).congr (e.mono Eq.symm)⟩

lemma no_bill [Spindle] [Loom] {p : Pier} (hk : k ≠ .nonlinear) (z : Ev (f = 0 ∧ H = 0)) :
    Ev (p.tab D k n f bg H = 0) := by
  filter_upwards [z] with i z
  have e : p.c.dResidual 0 bg 0 = 0 := by
    refine funext fun b => Prod.ext (funext fun j => funext fun v => dResidual_eik_zero ..) ?_
    refine funext fun ⟨v, θ⟩ => ?_
    rw [dResidual_wave_zero, Pi.zero_apply, smul_zero, neg_zero]
    rfl
  rw [Pier.tab, active, ite_eq_right hk, z.1, z.2, e, Loom.zero_bill]

/-- Given an expansion at the entrance to **any** stage, our plan
achieves any postcondition on corrections that follows from successful
advance of the interior story. In particular, by including agreement
with the communicated messages in the per-log games, `IPlays` gives
overlap agreement with the communicated history change after interpolation.

This applies both to building nonlinear expansions and responding
linearly to them. -/
theorem play_ok [Spindle] [Loom] [Flint.API] [Quart.Theory] [Transit] [Tram] [TramLite]
    [Passages] [Reduced.ReducedAPI]
    {special : Prop} (g : Fire h l d) (hDT : Tighten h.L D T)
    (hr : h.pier.Run D k n s (l.flame h.q d) f bg H)
    (hb : k ≠ .nonlinear → h.pier.Built D (n + 1) (l.flame h.q d) bg)
    (sp : s = .a → special → k ≠ .nonlinear ∧ Ev (f = 0 ∧ H = 0))
    {wins : Hy Story → Prop}
    (goal : ∀ Δ : Hy Story, h.pier.Advance T k n s (l.flame h.q d) f bg H Δ → wins Δ) :
    IPlays h (view h.q) T k n s f (l.seed h.q d) special (receipt h l d)
      bg H (play h.ω.K h.q D T k n s f bg H) wins := by
  obtain ⟨du, ut⟩ := inset_both hDT
  have du' := tighter g.core du
  have dt := tighter g.core hDT
  by_cases c : s = .c
  · subst s
    simp only [play, ite_eq_left]
    obtain ⟨p, _⟩ := Loom.finish du' hr hb
    apply plays_c
    · obtain ⟨m, e⟩ := p.shower.poly
      exact ⟨m, e.mono fun h => h.map _⟩
    · exact fun ℓ => serve g.core ut.small ut.large ut.lt (p.shower.screen ℓ)
    · intro e
      filter_upwards [p.low e] with i v
      funext r
      exact (congrArg (shine h.q) (congrFun v r)).trans (map_zero _)
    · exact fun _ e => goal _ (trim_advance p.advance ut.lt.le e)
    · refine (seen_view g.core ut.small (p.seen.mono ut.lt.le)).trans ?_
      exact Seen.of_ev (.of_forall fun b => replay_view ..)
  simp only [play, ite_eq_right c]
  let B : Hy (ℝ → Res) := h.pier.tab D k n f bg H
  have b := Loom.report dt.hall hr c
  refine plays_of b.poly
    (fun ℓ δ => h.pier.Ticket T k n s (canvas k bg H) (B ℓ) δ) ?_ ?_
  · intro m poly δ tickets Δ e
    have u := Pier.advance dt.inner (hr.mono dt.lt.le) c poly
      (b.image.mono fun a => a.mono dt.lt.le) (D := fun i => δ i) tickets
    exact goal _ (trim_advance u le_rfl e)
  intro ℓ
  obtain ⟨mid', inner⟩ := inset_both ut
  have pin : k = .pin → 4 ≤ n ∧ h.pier.Built D (n + 1) (l.flame h.q d) (canvas k bg H) := by
    intro e
    have hk : k ≠ .nonlinear := e.symm ▸ (by decide : Kind.pin ≠ .nonlinear)
    exact ⟨hr.pin e, by simp only [canvas, ite_eq_right hk]; exact hb hk⟩
  refine Entry.acts ⟨g, du, mid', inner, hr.row, hr.toTrial.canvas_fit, pin, b.quote ℓ,
    splice_of dt.lt.le hr.toTrial b ℓ g.core hDT.small⟩ c ?_
  intro e
  subst s
  refine Offer.make (Loom.through_source false ℓ du' hr (by simp)).1 ?_
  intro a
  obtain ⟨hk, z⟩ := sp rfl a
  have nb : Ev (B = 0) := no_bill hk z
  exact nb.mono fun e => congrFun e ℓ

/-! ## Nonlinear iteration -/

def dye (l : Lamp) (q : Inlet) : Gain →ₗ[ℝ] DomeAmp where
  toFun := l.flame q
  map_add' _ _ := by simp only [Lamp.flame, Lamp.strength, Pi.add_apply, add_mul, add_smul]
  map_smul' _ _ := by
    simp only [Lamp.flame, Lamp.strength, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, mul_smul]

lemma flame_reps (l : Lamp) (q : Inlet) (G : Grid Gain) :
    G.Reps (fun p => l.flame q (frame p)) :=
  (Grid.Reps.id.map frame).map (dye l q)

lemma Fire.rune [Flint.API] [Transit] (g : Fire h l d) (t : h.Range T) :
    h.pier.Rune h.ω.sub T (l.flame h.q d) where
  tame := g.tame t
  screen := g.screen t
  profile := by
    filter_upwards [g.flame_profile, g.core.top t] with i r e s m using r s (m.trans e)
  pure j := (g.ray_circle t j).mono fun e z m => ⟨l.ray_musical h.q d _ z, e z m⟩

lemma origin (g : h.Core) (t : h.Range T) (hn : 2 ≤ n) :
    h.pier.Built T n (l.flame h.q 0) 0 := by
  simp only [Lamp.flame, Lamp.strength, Pi.zero_apply, zero_mul, zero_smul]
  exact .zero ⟨g.pier, t⟩ hn

lemma law [Flint.API] [Transit] [Reduced.ReducedAPI]
    (g : h.Core) (v : h.FluxOK) (a : Ready h l) :
    (slate h l).Law h.L where
  origin t hn := origin g t hn
  restrict t _ _ r := Pier.Run.mono r t.lt.le
  zero _ _ := Pier.Shift.zero
  add _ _ := Pier.Shift.add
  shrink t _ r := Pier.Shift.mono r t.lt.le
  mix {T n k G x y} t hn nx rx z b ry r s p hp := by
    have old i : h.pier.Shift T 1 (x (k.node i)) := by
      rcases eq_or_lt_of_le hn with e | e
      · exact Pier.Shift.zero.congr ((z e.symm).mono fun e => by rw [e]; rfl)
      · exact (Pier.Trial.fit (Pier.Run.toTrial (b e _ (limited_const (k.node i))))).first
    have nx' : k.Next n G := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) nx
    exact Pier.Built.mix ⟨g.pier, t⟩ hn nx' rx old ry
      (A := fun i => l.flame h.q (frame (G.node i))) r s hp
      (.of_forall (flame_reps _ _ G p)) (Fire.rune ⟨g, v, a, limited_frame hp⟩ t)

section

variable [Spindle] [Loom] [Flint.API] [Quart.Theory] [Transit] [Tram] [TramLite]
  [Passages] [Reduced.ReducedAPI]

lemma builds (g : h.Core) (v : h.FluxOK) (a : Ready h l) :
    IBuilds h (view h.q) (slate h l) (fun d => l.seed h.q d) (builder h.ω.K h.q l) where
  law := law g v a
  kick {T d} t hd := by
    have b := inset_small t t.2 le_rfl
    obtain ⟨r, s, w⟩ := Loom.launch (tighter g b) (Fire.rune ⟨g, v, a, hd⟩ b.large)
    have e : Ev (Spindle.kick h.pier.bed (inset (15 * h.L) T) T (l.flame h.q d) =
        (builder h.ω.K h.q l).kick T d) := by
      filter_upwards [g.pier.eqL] with i e
      change h.q.c.L = h.L at e
      rw [← e]
      rfl
    refine ⟨r.congr e, s.congr e,
      (seen_view g t (w.congr e (.of_forall rfl))).trans (.of_ev (.of_forall fun b => ?_))⟩
    rw [song_view, Lamp.seed_castLight]
    rfl
  plays {T U n s d x} dt _ hd hx :=
    ⟨receipt h l d,
      play_ok ⟨g, v, a, hd⟩ dt hx (fun b => (b rfl).elim) (fun _ => False.elim)
        (fun _ r => ⟨r.run, r.shift rfl⟩)⟩

/-! ## Linear iteration -/

lemma responds (g : Fire h l d) (k' : k ≠ .nonlinear)
    (r : TameOn h.ω.sub (h.q.c.diamond (15 * h.L)) f)
    {special : Prop} (z : special → Ev (f = 0)) :
    IResponds h (view h.q) (slate h l) d (trial h l d k f) k f (l.seed h.q d)
      special (receipt h l d) (responder h.ω.K h.q l d k f) where
  initial t _ b := Pier.Built.linear b (clear_pull ⟨g.core.pier, t⟩ r)
    (by decide) le_rfl k' (fun _ => le_rfl)
  plays dt n nm b hx e := play_ok g dt hx
    (fun _ => Pier.Built.down b (by omega) nm)
    (fun s u => ⟨k', (z u.1).and (.of_forall (e u.2 s))⟩)
    (fun _ r => r.run)

theorem API.make : API where
  build := ⟨builder, fun _ _ => builds⟩
  respond := by
    refine ⟨responder, fun _ _ _ _ _ _ g v a d k r z => responds ⟨g, v, a, d⟩ ?_ r z⟩
    rcases k with rfl | rfl <;> decide

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Through.API.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
