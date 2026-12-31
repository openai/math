module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows.Orchestra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Rack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Spire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Test

/-!
# Passive variables and approximation

F.D5 and D8. Add passive variables to the active solver, and
at the same time allow perturbing away from the model stencil.
The doubled passive variables are ordinary parameters to the
active solver. We launch its solutions into joint passive
profiles, using two chosen parts to read the passive arguments.
By diagonal extension and then taking differences, we can
prescribe data with both passive slots free for a missing leg.

For the perturbation correction, we iterate in a product of
active command spaces (thus only need forward estimates on
the active maps). The precision loss stays the same.

We get a programming theorem for the transmission problem at
one slot (`Album.wages`): the hypotheses remaining are now
static data, with budget and placement-test conditions.
Finally we program the static data, delivering `Spire`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

section
namespace Rows

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

open Joint

section
variable [Boards] [Zoom] {d : Dim} {k : Kind}

structure Stage (d : Dim) (k : Kind) extends Room d k where
  passive : Tests TV

namespace Stage
variable (s : Stage d k)

def layout : Layout d k s.P := ⟨s.l, s.passive⟩

/-- Two passive parameters for the active solver. -/
@[instance_reducible] def doubled : Room d k where
  t := s.t
  q := s.q
  t0 := s.t0
  q0 := s.q0
  P := s.P × TV × TV
  R := s.R × (Fin 2 → ℝ) × (Fin 2 → ℝ)
  l := {
    widths := s.l.widths
    center := fun z => s.l.center z.1
    mark := fun i z => s.l.mark i z.1
    tests := s.l.tests.join (s.passive.prod s.passive)
  }
  z p := s.z p.1
  tau _ := s.tau _
  zeta _ := s.zeta _
  slot _ := s.slot _
  fuel _ := s.fuel _
  price_tau _ := s.price_tau _
  price a _ := s.price a _
  lift a := (s.lift a).comp LiftsOn.id.fst (Set.mapsTo_univ ..)
  slow a := by rintro _ ⟨_, _, h, rfl⟩; exact s.slow a h
  walk h := s.walk h.1
  tie h := s.tie h.1
  plot := by rintro _ ⟨_, _, h, rfl⟩; exact s.plot h
  spot := s.spot
  spot_x := s.spot_x
  pulse := s.pulse
  pulse_b := s.pulse_b
  xWidth := s.xWidth
  bWidth := s.bWidth
  center _ := s.center _
  hit _ := s.hit _
  x _ := s.x _
  drift _ := s.drift _
  sep _ := s.sep _

lemma opens {δ r} (h : s.Opens δ r) : s.doubled.Opens δ r where
  low _ := h.low _
  tiny := by
    obtain ⟨e, he, ht⟩ := h.tiny
    refine ⟨e, he, ?_⟩
    rintro _ ⟨_, _, hp, rfl⟩
    exact ht hp

/-! ## Launching with two passive lookups -/

abbrev Pair (d : Dim) := d.Part × d.Part

/-- Passive arguments read off at a missing-leg restriction. -/
def atM (r : Pair d) (j : d.Part) (z : XT × YT) : TV × TV :=
  (if r.1 = j then z.2.2 else z.1.2, if r.2 = j then z.2.2 else z.1.2)

abbrev Commands := Span d k s.P × Open d k s.P × Bulk s.P
abbrev Equations := Open d k s.P × Bulk s.P

def Valid (f : s.Commands) : Prop :=
  s.layout.SpanOK f.1 ∧ s.layout.OpenOK f.2.1 ∧ s.layout.BulkOK f.2.2

def Accept (g : s.Equations) : Prop :=
  s.layout.OpenOK g.1 ∧ s.layout.BulkOK g.2

theorem firmValid : Firm s.Valid :=
  s.layout.firm_span.prod (s.layout.firm_open.prod s.layout.firm_bulk)

theorem firmAccept : Firm s.Accept :=
  s.layout.firm_open.prod s.layout.firm_bulk

variable (r : Pair d)

def toY (f : s.doubled.Cmd) : s.Commands :=
  (fun e o p y => f (.span e o) (p, (y r.1).2, (y r.2).2) (fun j => (y j).1),
   fun i a b p z => f (.debt i a b) (p, atM r (d.part i) z) (z.1.1, z.2.1),
   fun a b p z => f (.metric a b) (p, z.2, z.2) z.1)

def toZ (g : s.doubled.Task) : s.Equations :=
  (fun i a b p z => g (.miss i a b) (p, atM r (d.part i) z) (z.1.1, z.2.1),
   fun μ ν p z => g (.stress μ ν) (p, z.2, z.2) z.1)

theorem toY_add (f g) : s.toY r (f + g) = s.toY r f + s.toY r g := rfl

theorem toZ_add (f g) : s.toZ r (f + g) = s.toZ r f + s.toZ r g := rfl

theorem toY_price {f q} (h : Price q f) : Price q (s.toY r f) :=
  ⟨fun _ _ _ _ => h _ _ _, fun _ _ _ _ _ => h _ _ _, fun _ _ _ _ => h _ _ _⟩

theorem toZ_price {g q} (h : Price q g) : Price q (s.toZ r g) :=
  ⟨fun _ _ _ _ _ => h _ _ _, fun _ _ _ _ => h _ _ _⟩

lemma to_x {f} (h : s.doubled.Good .x f) :
    Comfy s.l.tests s.layout.X (fun p z => f (p, z.2, z.2) z.1) := by
  refine h.toComfy.comp _ _ ?_
    (fun _ _ hp hz => ⟨⟨hp, hz.2, hz.2⟩, hz.1⟩)
    (fun _ _ _ _ hp hz => ⟨⟨hp, hz.2, hz.2⟩, hz.1⟩)
    (fun _ _ hx => ⟨hx, trivial⟩)
    (fun _ _ hp => h.slow _ ⟨_, _, hp, rfl⟩)
  have g : Lifts (fun z : s.P × XT => z) := LiftsOn.id
  exact (g.fst.pair (g.snd.snd.pair g.snd.snd)).pair g.snd.fst

lemma to_w {e f} (h : s.doubled.Good (.w e) f) :
    Comfy s.l.tests (s.layout.W e)
      (fun p y => f (p, (y r.1).2, (y r.2).2) (fun j => (y j).1)) := by
  refine h.toComfy.comp _ _ ?_
    (fun _ _ hp hz => ⟨⟨hp, (hz _).2, (hz _).2⟩, fun j => (hz j).1⟩)
    (fun _ _ _ _ hp hz => ⟨⟨hp, (hz _).2, (hz _).2⟩, fun j => (hz j).1⟩)
    (fun _ _ hx j => ⟨hx j, trivial⟩)
    (fun _ _ hp => h.slow _ ⟨_, _, hp, rfl⟩)
  have g : Lifts (fun z : s.P × (d.Part → YT) => z) := LiftsOn.id
  exact (g.fst.pair ((g.snd.apply _).snd.pair (g.snd.apply _).snd)).pair
    (.pi fun i => (g.snd.apply i).fst)

lemma to_m {i f} (h : s.doubled.Good (.m i) f) :
    Comfy s.l.tests (s.layout.M i)
      (fun p z => f (p, atM r (d.part i) z) (z.1.1, z.2.1)) := by
  unfold atM
  refine h.toComfy.comp _ _ ?_ ?_ ?_
    (fun _ _ hx => ⟨⟨hx.1, trivial⟩, hx.2, trivial⟩)
    (fun _ _ hp => h.slow _ ⟨_, _, hp, rfl⟩)
  · have g : Lifts (fun z : s.P × (XT × YT) => z) := LiftsOn.id
    refine (g.fst.pair (.pair ?_ ?_)).pair (g.snd.fst.fst.pair g.snd.snd.fst)
    all_goals
      split_ifs
      · exact g.snd.snd.snd
      · exact g.snd.fst.snd
  · intro p z hp hz
    refine ⟨⟨hp, ?_, ?_⟩, hz.1.1, hz.2.1⟩
    all_goals
      dsimp only
      split_ifs
      · exact hz.2.2
      · exact hz.1.2
  · intro p p' z z' hp hz
    refine ⟨⟨hp, ?_, ?_⟩, hz.1.1, hz.2.1⟩
    all_goals
      dsimp only
      split_ifs
      · exact hz.2.2
      · exact hz.1.2

theorem toY_valid {f} (h : s.doubled.Sound Input.pad f) : s.Valid (s.toY r f) :=
  ⟨fun e o => s.to_w r (h (.span e o)), fun i a b => s.to_m r (h (.debt i a b)),
    fun a b => s.to_x (h (.metric a b))⟩

theorem toZ_accept {g} (h : s.doubled.Sound Output.pad g) : s.Accept (s.toZ r g) :=
  ⟨fun i a b => s.to_m r (h (.miss i a b)), fun a b => s.to_x (h (.stress a b))⟩

abbrev Patch (d : Dim) := Option d.Part

def base : Pair d := (0, 0)

def wing (i : d.Part) : Pair d := (i + 1, i)

def launch : Patch d → s.doubled.Cmd → s.Commands
  | none, f => s.toY base f
  | some i, f => s.toY (wing i) f - s.toY base f

def land : Patch d → s.doubled.Task → s.Equations
  | none, g => s.toZ base g
  | some i, g => s.toZ (wing i) g - s.toZ base g

variable (j : Patch d)

theorem launch_add (f g) : s.launch j (f + g) = s.launch j f + s.launch j g := by
  cases j
  · rfl
  · simp only [launch, toY_add]
    abel

theorem launch_valid {f} (h : s.doubled.Sound Input.pad f) : s.Valid (s.launch j f) := by
  cases j
  · exact s.toY_valid _ h
  · exact s.firmValid.sub (s.toY_valid _ h) (s.toY_valid _ h)

theorem launch_price {f q} (h : Price q f) : Price q (s.launch j f) := by
  cases j
  · exact s.toY_price _ h
  · exact (s.toY_price _ h).sub (s.toY_price _ h)

theorem land_price {g q} (h : Price q g) : Price q (s.land j g) := by
  cases j
  · exact s.toZ_price _ h
  · exact (s.toZ_price _ h).sub (s.toZ_price _ h)

/-- Read data on the passive pair, for use with the active
solver. Wing patch: only one part receives missing data. -/
def feed (g : s.Equations) : s.doubled.Task
  | .miss i a b => if j = none ∨ j = some (d.part i) then
      fun p z => g.1 i a b p.1 ((z.1, p.2.1), (z.2, p.2.2)) else 0
  | .stress μ ν => fun p x => g.2 μ ν p.1 (x, p.2.1)

theorem feed_price {g q} (h : Price q g) : Price q (s.feed j g) := by
  rintro (⟨i, a, b⟩|⟨μ, ν⟩)
  · rw [feed]
    split
    · exact fun _ _ => h.1 _ _ _ _ _
    · exact .zero
  · exact fun _ _ => h.2 _ _ _ _

theorem feed_sound {g q} (h : s.Accept g) (p : Price q g) :
    s.doubled.Sound Output.pad (s.feed j g) := by
  intro o
  refine ⟨?_, _, s.feed_price j p o⟩
  cases o with
  | miss i a b =>
    rw [feed]
    split
    · refine (h.1 i a b).comp _ _ ?_
        (fun _ _ hp hz => ⟨hp.1, ⟨hz.1, hp.2.1⟩, hz.2, hp.2.2⟩)
        (fun _ _ _ _ hp hz => ⟨hp.1, ⟨hz.1, hp.2.1⟩, hz.2, hp.2.2⟩)
        (fun _ _ hx => ⟨hx.1.1, hx.2.1⟩) ?_
      · have e : Lifts (fun z : s.doubled.P × (X3 × Y2) => z) := LiftsOn.id
        exact e.fst.fst.pair
          ((e.snd.fst.pair e.fst.snd.fst).pair (e.snd.snd.pair e.fst.snd.snd))
      · rintro _ y ⟨_, v, hp, rfl⟩
        exact (h.1 i a b).slow ((y.1, v.1), y.2, v.2) hp
    · exact .zero
  | stress μ ν =>
    rw [feed]
    refine (h.2 μ ν).comp _ _ ?_
      (fun _ _ hp hz => ⟨hp.1, hz, hp.2.1⟩)
      (fun _ _ _ _ hp hz => ⟨hp.1, hz, hp.2.1⟩)
      (fun _ _ hx => hx.1) ?_
    · have e : Lifts (fun z : s.doubled.P × X3 => z) := LiftsOn.id
      exact e.fst.fst.pair (e.snd.pair e.fst.snd.fst)
    · rintro _ y ⟨_, v, hp, rfl⟩
      exact (h.2 μ ν).slow (y, v.1) hp

theorem assemble (g : s.Equations) : ∑ i, s.land i (s.feed i g) = g := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · funext i a b p z
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single (d.part i)]
    · simp [land, toZ, feed, atM, wing]
    · intro j _ h
      simp [land, toZ, feed, h]
    · simp
  · simp [land, toZ, feed, Prod.snd_sum]

/-! ## Response to launches -/

section
variable (t : System d k)

def response (y : s.Commands) : s.Equations :=
  (t.rhs.mend s.z y.1 y.2.1, if t.stress then t.rhs.pay s.z y.1 y.2.1 y.2.2 else 0)

theorem echo_miss (f) :
    (s.response t (s.toY r f)).1 + (s.toZ r (s.doubled.slack t f)).1 =
    (s.toZ r (s.doubled.run t f)).1 := by
  funext i a b p z
  simp only [Pi.add_apply, toZ, s.doubled.run_miss]
  rfl

lemma pay_toY (f μ ν p x) :
    t.rhs.pay s.z (s.toY r f).1 (s.toY r f).2.1 (s.toY r f).2.2 μ ν p x =
      t.rhs.stress (s.z p)
        (fun e o => f (.span e o) (p, x.2, x.2))
        (fun i a b => f (.debt i a b) (p, x.2, x.2))
        (fun a b => f (.metric a b) (p, x.2, x.2)) μ ν x.1 := by
  simp [Tail.pay, toY, atM]
  rfl

theorem echo (f) :
    s.response t (s.toY r f) + s.toZ r (s.doubled.slack t f) =
    s.toZ r (s.doubled.run t f) := by
  refine Prod.ext (s.echo_miss r t f) ?_
  funext μ ν p x
  simp only [Prod.snd_add, Pi.add_apply, toZ, response, s.doubled.run_stress]
  split
  · rw [pay_toY]; rfl
  · rfl

def quiet : System d k := ⟨false, t.rhs⟩

theorem echo_quiet (f) :
    (s.response t (s.toY r f)).1 = (s.toZ r (s.doubled.run (quiet t) f)).1 := by
  have z : (s.toZ r (s.doubled.slack (quiet t) f)).1 = 0 := by
    funext i a b p x
    simp [toZ, s.doubled.slack_off (quiet t) rfl]
  simpa only [z, add_zero] using! s.echo_miss r (quiet t) f

theorem response_diag (f) :
    (s.response t (s.toY r f)).2 = (s.response t (s.toY base f)).2 := by
  rw [eq_sub_of_add_eq (s.echo r t f), eq_sub_of_add_eq (s.echo base t f)]
  rfl

theorem echo_wing (i : d.Part) (f) :
    s.response t (s.toY (wing i) f) - s.response t (s.toY base f) =
    s.land (some i) (s.doubled.run (quiet t) f) := by
  rw [land]
  apply Prod.ext
  · simp only [Prod.fst_sub, echo_quiet]
  · rw [Prod.snd_sub, Prod.snd_sub, s.response_diag (wing i), sub_self]
    exact (sub_self _).symm

end

/-! ## Correcting a perturbation -/

variable (t : System d k)

structure Near (A : s.Commands → s.Equations) (gain : ℝ) : Prop where
  ok {y} : s.Valid y → s.Accept (A y)
  add {y z} : s.Valid y → s.Valid z → A (y + z) = A y + A z
  price {y q} : s.Valid y → Price q y → Price (q + gain) (A y - s.response t y)

def system : Patch d → System d k
  | none => t
  | some _ => quiet t

/-- Variable for iteration. -/
abbrev Listeners := Patch d → s.doubled.Cmd

def Full (f : s.Listeners) : Prop :=
  ∀ j, s.doubled.Sound Input.pad (f j)

def merge (f : s.Listeners) : s.Commands :=
  ∑ j, s.launch j (f j)

def tip (f : s.Listeners) : s.Equations :=
  s.toZ base (s.doubled.slack t (f none))

def play (A : s.Commands → s.Equations) (f : s.Listeners) : s.Equations :=
  A (s.merge f) + s.tip t f

def proxy (f : s.Listeners) : s.Equations :=
  ∑ j, s.land j (s.doubled.run (system t j) (f j))

lemma firmFull : Firm s.Full := .pi fun _ => s.doubled.firm_sound _

lemma merge_valid {f} (h : s.Full f) : s.Valid (s.merge f) :=
  (subgroup s.firmValid).sum_mem fun j _ => s.launch_valid _ (h j)

lemma merge_price {f q} (h : Price q f) : Price q (s.merge f) :=
  .sum fun j _ => s.launch_price _ (h j)

lemma merge_add (f g) : s.merge (f + g) = s.merge f + s.merge g := by
  simp [merge, launch_add, Finset.sum_add_distrib]

lemma tip_add (f g) : s.tip t (f + g) = s.tip t f + s.tip t g := by
  simp [tip, Room.slack_add, toZ_add]

lemma tip_price [ElemTheory] {f q} (h : Price q f) : Price q (s.tip t f) :=
  s.toZ_price _ (s.doubled.slack_price _ _ _ (h none))

namespace Near
variable {s t} {A : s.Commands → s.Equations} {gain : ℝ} (h : s.Near t A gain)

include h

lemma play_accept [ArcTheory] [ElemTheory] {f} (hf : s.Full f) :
    s.Accept (s.play t A f) :=
  s.firmAccept.add (h.ok (s.merge_valid hf))
    (s.toZ_accept _ (s.doubled.slack_sound _ _ (hf none)))

lemma play_add {f g} (hf : s.Full f) (hg : s.Full g) :
    s.play t A (f + g) = s.play t A f + s.play t A g := by
  rw [play, play, play, tip_add, merge_add, h.add (s.merge_valid hf) (s.merge_valid hg)]
  exact add_add_add_comm _ _ _ _

lemma sub {y z} (hy : s.Valid y) (hz : s.Valid z) : A (y - z) = A y - A z :=
  eq_sub_of_add_eq (by rw [← h.add (s.firmValid.sub hy hz) hz, sub_add_cancel])

lemma sum {ι : Type} (l : Finset ι) (y : ι → s.Commands) (hy : ∀ i, s.Valid (y i)) :
    A (∑ i ∈ l, y i) = ∑ i ∈ l, A (y i) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using (h.add s.firmValid.zero s.firmValid.zero).symm
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact h.add (hy i) ((subgroup s.firmValid).sum_mem fun j _ => hy j)

lemma discrepancy {f r} (hf : s.Full f) (p : Price r f) :
    Price (r + gain) (s.play t A f - s.proxy t f) := by
  rw [play, merge, h.sum _ _ (fun j => s.launch_valid _ (hf j)), proxy,
    Fintype.sum_option, Fintype.sum_option, add_right_comm _ _ (s.tip t f), add_sub_add_comm]
  have ok i j := s.toY_valid i (hf j)
  have k i j := h.price (ok i j) (s.toY_price _ (p.apply j))
  apply Price.add
  · rw [launch, land, system, tip, ← s.echo, add_sub_add_right_eq_sub]
    exact k base none
  · rw [← Finset.sum_sub_distrib]
    apply Price.sum
    intro i _
    rw [system, ← s.echo_wing, launch, h.sub (ok _ _) (ok _ _), sub_sub_sub_comm]
    exact (k _ _).sub (k _ _)

end Near

def Headphones (loss : ℝ) : Prop :=
  Plays t s.doubled loss ∧ Plays (quiet t) s.doubled loss

namespace Headphones
variable {s t} {A : s.Commands → s.Equations} {loss gain : ℝ} (hp : s.Headphones t loss)
include hp

lemma all (j) : Plays (system t j) s.doubled loss :=
  match j with
  | none => hp.1
  | some _ => hp.2

lemma price {f q} (hf : s.Full f) (p : Price q f) :
    Price (q - loss) (s.proxy t f) :=
  .sum fun j _ => s.land_price _ ((hp.all j).forward _ _ (hf j) (p j))

lemma proxy (g q) (hg : s.Accept g) (p : Price q g) :
    ∃ f, s.Full f ∧ Price (q - loss) f ∧ s.proxy t f = g := by
  choose f hf pf e using fun j =>
    (hp.all j).backward _ _ (s.feed_sound j hg p) (s.feed_price j p)
  refine ⟨f, hf, pf, ?_⟩
  simp only [Stage.proxy, e, assemble]

lemma cont (h : s.Near t A gain) (q : ℝ) :
    ∃ r, ∀ f, s.Full f → Price r f → Price q (s.play t A f) := by
  use max (q + loss) (q - gain)
  intro f hf p
  rw [← sub_add_cancel (s.play t A f) (s.proxy t f)]
  refine ((h.discrepancy hf p).mono ?_).add ((hp.price hf p).mono ?_)
  · exact sub_le_iff_le_add.mp (le_max_right _ _)
  · exact le_sub_iff_add_le.mpr (le_max_left _ _)

variable [ArcTheory] [ElemTheory]

theorem exact_play (h : s.Near t A gain) (net : loss < gain)
    {g q} (hg : s.Accept g) (p : Price q g) :
    ∃ f, s.Full f ∧ Price (q - loss) f ∧ s.play t A f = g := by
  refine correct_price s.firmFull _ (fun _ _ => h.play_add) (hp.cont h)
    _ _ (sub_pos.mpr net) ?_ _ hg p
  intro r _ g hg pg
  obtain ⟨f, hf, pf, e⟩ := hp.proxy _ _ hg pg
  refine ⟨f, hf, pf, s.firmAccept.sub hg (h.play_accept hf), ?_⟩
  rw [← e]
  exact (h.discrepancy hf pf).sub_symm.mono (by linarith)

end Headphones

/-! ## Removing the slack -/

lemma tip_where (f) (i a b) (h : (s.tip t f).1 i a b ≠ 0) :
    t.stress ∧ (∃ j, i = pin d k j) ∧ a = 0 ∧ b = 0 :=
  s.doubled.slack_where t (f none) i a b fun e => h <| by
    funext p z; simp [tip, toZ, e]

lemma tip_miss (f) (ht : t.stress = false) : (s.tip t f).1 = 0 := by
  funext i a b p z
  simp [tip, toZ, s.doubled.slack_off t ht]

lemma tip_stress (f) (ht : t.stress = true) (h : Wage.Symm (s.tip t f).2) :
    (s.tip t f).2 = 0 := by
  funext i j p x
  have skew : (s.tip t f).2 i j p x = -(s.tip t f).2 j i p x := by
    simp [tip, toZ, Room.slack, ht]
  rw [h j i] at skew
  rw [← add_eq_zero_iff_eq_neg, ← two_mul] at skew
  exact (mul_eq_zero.mp skew).resolve_left two_ne_zero

end Stage

open Wage

variable [Request] [Design] [Forecast] {b : Book} [ArcTheory] [ElemTheory]

namespace Stage

variable {s : Stage dims k} {w : Stall b k s.P}

set_option backward.isDefEq.respectTransparency.types false in
lemma tip_pin (e : s.z = w.stamp) (t : System dims k) {f q} (p : Price q f) :
    Pinned w (-(s.tip t f).1) where
  price := ⟨_, Price.neg (s.tip_price t p).1⟩
  where_ i a b h := (s.tip_where t f i a b (neg_ne_zero.mp h)).2
  diag r p h i a b z := by
    suffices g : Price r ((s.tip t f).1 i a b p z) from g.neg
    by_cases n : (s.tip t f).1 i a b = 0
    · rw [n]
      exact Price.zero (A := KC)
    obtain ⟨_, _, rfl, rfl⟩ := s.tip_where t f i a b n
    simp only [tip, toZ]
    apply s.doubled.slack_diag
    let u := if 0 = dims.part i then z.2.2 else z.1.2
    have a := (h i (z.1.1, u)).neg
    rw [← e] at a
    simp only [Pi.neg_apply, neg_neg, tip, toZ, atM, base, ite_self] at a
    exact a

/-- Reduction of actual transmission at a stage to active
service. Always require missing-only service, also when solving
the stress system (for the off-diagonal correction). -/
theorem solves (e : s.z = w.stamp)
    (t : Wage.Tailor k) (H : ℕ) (net : loss b H < accuracy b H)
    (hm : Plays ⟨false, t⟩ s.doubled (loss b H))
    (hs : k = .loom → Plays ⟨true, t⟩ s.doubled (loss b H)) :
    Solves H t w s.layout where
  missing {m} h q R hR p := by
    let A : s.Commands → s.Equations := fun y => (m y.1 y.2.1, 0)
    let T : System dims k := ⟨false, t⟩
    have hp : s.Headphones T (loss b H) := ⟨hm, hm⟩
    have g : s.Near T A (accuracy b H) := {
      ok := fun a => ⟨h.ok a.1 a.2.1, s.layout.firm_bulk.zero⟩
      add := fun a b => Prod.ext (h.add a.1 a.2.1 b.1 b.2.1) (zero_add _).symm
      price := by
        intro y _ a p
        rw [response, e]
        refine ⟨h.compare a.1 a.2.1 p.1 p.2.1, ?_⟩
        change Price _ (0 - (0 : Bulk s.P))
        rw [sub_zero]
        exact .zero
    }
    obtain ⟨f, hf, pf, u⟩ := hp.exact_play g net (g := (R, 0)) ⟨hR, s.layout.firm_bulk.zero⟩
      (q := q) ⟨p, .zero⟩
    have y := s.merge_valid hf
    have py := s.merge_price pf
    refine ⟨_, _, ?_, y.1, y.2.1, py.1, py.2.1⟩
    have E := congrArg Prod.fst u
    rw [play, Prod.fst_add, tip_miss _ _ _ rfl, add_zero] at E
    exact E
  stress hk m S h g q F hF p sym := by
    let A : s.Commands → s.Equations := fun y => (m y.1 y.2.1, S y.1 y.2.1 y.2.2)
    let T : System dims k := ⟨true, t⟩
    have hp : s.Headphones T (loss b H) := ⟨hs hk, hm⟩
    have k : s.Near T A (accuracy b H) := {
      ok := fun a => ⟨h.ok a.1 a.2.1, (g.ok a.1 a.2.1 a.2.2).1⟩
      add := fun a b => Prod.ext (h.add a.1 a.2.1 b.1 b.2.1)
        (g.add a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2)
      price := by
        intro y _ a p
        rw [response, e]
        exact ⟨h.compare a.1 a.2.1 p.1 p.2.1, g.compare a.1 a.2.1 a.2.2 p.1 p.2.1 p.2.2⟩
    }
    obtain ⟨f, hf, pf, u⟩ := hp.exact_play k net (g := (0, F)) ⟨s.layout.firm_open.zero, hF⟩
      (q := q) ⟨.zero, p⟩
    have y := s.merge_valid hf
    have py := s.merge_price pf
    refine ⟨_, _, _, ?_, ?_, y.1, y.2.1, y.2.2, py.1, py.2.1, py.2.2⟩
    · have sa : Wage.Symm (A (s.merge f)).2 := (g.ok y.1 y.2.1 y.2.2).2
      have E : (A (s.merge f)).2 + (s.tip T f).2 = F := congrArg Prod.snd u
      have z : Wage.Symm (s.tip T f).2 := by
        rw [eq_sub_of_add_eq' E]
        exact fun i j => congrArg₂ (· - ·) (sym i j) (sa i j)
      rw [tip_stress _ _ _ rfl z, add_zero] at E
      exact E
    · change Pinned w (A (s.merge f)).1
      rw [add_eq_zero_iff_eq_neg.mp (show _ + (s.tip T f).1 = 0 from congrArg Prod.fst u)]
      exact tip_pin e T pf

end Stage
end

/-! ## Programming wages -/

variable [Boards] [FrameTheory] {d : Dim} {k : Kind}

/-- Calibrated rotor; tuned to target precision H. -/
structure Cut (t : System d k) (H : ℕ) where
  r : Rotor d k
  ready : r.Ready FrameTheory.copattern (board d k).fuel
  depth : (65 * r.ordinal + 2) * 4 ≤ H
  charge : ℕ
  service : Service t r.delta (2 * H) charge

structure Album (t : Tailor d k) (H : ℕ) where
  stress : Fin 2 → Bool
  miss : ∃ i, stress i = false
  both : k = .loom → ∃ i, stress i = true
  cut (i) : Cut ⟨stress i, t⟩ H

def Album.rotors {t : Tailor d k} {H} (a : Album t H) (i : Fin 2) :=
  (a.cut i).r

def Album.budget {t : Tailor d k} {H} (a : Album t H) :=
  (∑ i, (a.rotors i).budget) + ∑ i, (a.cut i).charge

lemma Album.budget_le {t : Tailor d k} {H} (a : Album t H) (i : Fin 2) :
    (a.rotors i).budget ≤ a.budget ∧ (a.cut i).charge ≤ a.budget := by
  unfold budget
  exact ⟨le_add_right (Finset.single_le_sum (f := fun j => (a.rotors j).budget)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)),
    le_add_left (Finset.single_le_sum (f := fun j => (a.cut j).charge)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩

open Wage Place.Voltage

variable [Request] [Design] [Ingot] [Touch.Battery]

section

variable [Forecast] [Zoom] {b : Book} {proj : Storm 2 → Tempest k 2}
  {P P' : Type} [Reps P P'] {w : Stall b k P} {l : Layout dims k P}
  (h : w.Ready proj l)

include h in
lemma d_pos : 0 < b.d := mul_pos h.pos (db_pos _)

@[instance_reducible] def stage : Stage dims k where
  t := b.d / 5
  q := fee b
  t0 := (div_pos (d_pos h) (by norm_num)).le
  q0 := div_pos (d_pos h) (Nat.cast_pos.mpr (c_pos (by decide)))
  P := P
  R := P'
  l := l.toPattern
  passive := l.passive
  z := w.stamp
  tau _ := rfl
  zeta _ := rfl
  slot _ i := by cases i <;> rfl
  fuel p := Boards.works _ (h.fuel p)
  price_tau _ := h.tau
  price v p := by
    rw [show cost v = Stall.cost v from by cases v <;> rfl]
    exact h.price v p
  lift := h.lifts
  slow a := fun u => h.slow a u
  walk u i j := by rw [h.walk u]
  tie e := congrArg _ (h.tie e)
  plot {p} u i j := by
    have e := (h.vary u i j).2.2.1
    have x : (w.stamp (p i)).s.x = (w.stamp (p j)).s.x :=
      congrArg (fun L a => (L a).vX) e
    have z : (w.stamp (p i)).s.z = (w.stamp (p j)).s.z :=
      congrArg (fun L a => (L a).vZ) e
    refine ⟨x, ?_⟩
    funext a
    simp only [Stamp.drift, Sample.cost, x, z]
    rfl
  spot := h.spot
  spot_x := h.spot_x
  pulse := h.pulse
  pulse_b := h.pulse_b
  xWidth := h.xWidth
  bWidth := h.bWidth
  center := h.center
  hit := h.hit
  x := h.x
  drift := h.drift
  sep := h.sep

variable {t : Wage.Tailor k} {H : ℕ} (a : Album t H)
  (e : ∀ g cash, proj (Ingot.storm g cash) = Rotor.tempest a.rotors g cash)
  (tests : ∀ i, (a.rotors i).test ∈ Touch.Battery.tests)
  (budget : a.budget ≤ c 17)

include h e tests budget

lemma opens (i : Fin 2) :
    (stage h).Opens (a.rotors i).delta ((a.rotors i).loss b.d) := by
  have gr := Rotor.Ready.guarantee a.rotors i (a.cut i).ready
  have et p : w.tempest proj p = Rotor.tempest a.rotors (w.germ p) (w.cash p) := e _ _
  have ev p : (stage h).eval p (a.rotors i).delta =
      ((w.tempest proj p).test b w.τ w.date (w.lines p) i (w.chit p) : KC) := by
    rw [et]
    exact gr.eval _ _ _ _ _ (h.fuel p)
  constructor
  · intro p
    rw [ev, et]
    exact (gr.low _ _ _ _ _ _ _
      ((a.budget_le i).1.trans budget) h.pos (h.germ p) (h.cash p) (h.valid p)
      (h.pass p _ (tests i)) (et p ▸ h.lit p) (et p ▸ h.stable p)).ofK
  · have ratio : (1 : ℝ) < b.page.ratio := by exact_mod_cast b.page.one_lt_ratio
    refine ⟨b.i 11, mul_pos h.pos (div_pos (pow_pos (Real.log_pos ratio) _) (by linarith)), ?_⟩
    intro p hp u v
    obtain ⟨g, f, l, c⟩ := h.vary hp u v
    have t : w.tempest proj (p u) = w.tempest proj (p v) := by rw [et, et, g, f]
    obtain ⟨z, hz, d⟩ := (h.stable (p u)).shift i _ _ (h.valid _) (h.valid _) c
    refine ⟨_, hz.ofK, ?_⟩
    rw [ev, ev, ← t, ← l, d, KC.ofK_mul, KC.ofK_add, KC.ofK_one]

lemma plays (hH : 0 < H) (i : Fin 2) :
    Plays ⟨a.stress i, t⟩ (stage h).doubled (loss b H) := by
  have d := d_pos h
  refine (a.cut i).service _ _ _ ((stage h).opens (opens h a e tests budget i)) ?_ ?_ ?_
  · unfold Rotor.loss
    positivity
  · have q := (stage h).q0
    change 0 < fee b at q
    have hc : ((a.cut i).charge : ℝ) * fee b ≤ b.d := calc
      _ ≤ c 17 * fee b := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (a.budget_le i).2.trans budget) q.le
      _ = _ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (c_pos (by decide)).ne')
    have depth : 65 * ((a.rotors i).ordinal : ℝ) + 2 ≤ H / (4 : ℝ) := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      exact_mod_cast (a.cut i).depth
    change (a.rotors i).loss b.d + _ * fee b ≤ _
    unfold Rotor.loss Wage.loss
    linarith [mul_le_mul_of_nonneg_right depth d.le]
  · change Wage.loss b H < _ * (b.d / 5)
    push_cast
    unfold Wage.loss
    linarith [mul_pos (Nat.cast_pos.mpr hH) d]

end

theorem Album.wages [ArcTheory] [ElemTheory]
    {proj : ∀ [Zoom], Storm 2 → Tempest k 2}
    {t : Wage.Tailor k} {H} (a : Album t H) (hH : 0 < H)
    (e : ∀ [Zoom] g cash, proj (Ingot.storm g cash) = Rotor.tempest a.rotors g cash)
    (tests : ∀ i, (a.rotors i).test ∈ Touch.Battery.tests)
    (budget : a.budget ≤ c 17) :
    Wages proj H t := by
  intro _ _ b P P' _ w l h
  refine Stage.solves (s := stage h) (w := w) rfl t H ?_ ?_ ?_
  · unfold loss accuracy
    linarith [mul_pos (Nat.cast_pos.mpr hH) (d_pos h)]
  · obtain ⟨i, hi⟩ := a.miss
    rw [← hi]
    exact plays h a e tests budget hH i
  · intro hk
    obtain ⟨i, hi⟩ := a.both hk
    rw [← hi]
    exact plays h a e tests budget hH i

/-! ## Support of passive stencil outputs

For these auxiliary inclusions (useful e.g. when the comparison estimates
are only available on support), we can freeze passive arguments.
-/

namespace Stage
omit [Request] [Design] [FrameTheory] [Ingot] [Touch.Battery]
variable [Zoom] (s : Stage d k)

/-- Freeze passive slots, with a common pair for open profiles. -/
def freeze (y : s.Commands) (x z : TV) (g : d.Part → TV) : s.Cmd
  | .span e o => fun p w => y.1 e o p fun i => (w i, g i)
  | .debt i a b => fun p w => y.2.1 i a b p ((w.1, x), (w.2, z))
  | .metric μ ν => fun p w => y.2.2 μ ν p (w, x)
  | _ => 0

lemma freeze_valid {y q} (h : s.Valid y) (p : Price q y) (x z g) :
    s.Sound Input.pad (s.freeze y x z g) := by
  intro r
  cases r
  case span e o =>
    rw [freeze]
    refine ⟨(h.1 e o).comp _ _ ?_
      (fun _ _ a b => ⟨a, fun i => ⟨b i, s.passive.const _⟩⟩)
      (fun _ _ _ _ a b => ⟨a, fun i => ⟨b i, s.passive.self _⟩⟩)
      (fun _ _ b i => (b i).1)
      (fun _ _ t => (h.1 e o).slow _ t),
      q, fun _ _ => p.1 _ _ _ _⟩
    exact LiftsOn.id.fst.pair (.pi fun i => (LiftsOn.id.snd.apply i).pair (.const _))
  case debt i a b =>
    rw [freeze]
    refine ⟨(h.2.1 i a b).comp _ _ ?_
      (fun _ _ hp w => ⟨hp, ⟨w.1, s.passive.const _⟩, w.2, s.passive.const _⟩)
      (fun _ _ _ _ hp w => ⟨hp, ⟨w.1, s.passive.self _⟩, w.2, s.passive.self _⟩)
      (fun _ _ w => ⟨w.1.1, w.2.1⟩)
      (fun _ _ t => (h.2.1 i a b).slow _ t),
      q, fun _ _ => p.2.1 _ _ _ _ _⟩
    exact LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.pair (.const _)).pair
      (LiftsOn.id.snd.snd.pair (.const _)))
  case metric μ ν =>
    rw [freeze]
    refine ⟨(h.2.2 μ ν).comp _ _ ?_
      (fun _ _ a b => ⟨a, b, s.passive.const _⟩)
      (fun _ _ _ _ a b => ⟨a, b, s.passive.self _⟩)
      (fun _ _ b => b.1)
      (fun _ _ t => (h.2.2 μ ν).slow _ t),
      q, fun _ _ => p.2.2 _ _ _ _⟩
    exact LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const _))
  all_goals exact .zero

variable [ArcTheory] [ElemTheory] (t : Rows.Tailor d k) {y : s.Commands} {q : ℝ}

lemma pay_supp (h : s.Valid y) (py : Price q y) (μ ν p x)
    (nonzero : t.pay s.z y.1 y.2.1 y.2.2 μ ν p x ≠ 0) : s.layout.X.fits p x := by
  have f := s.freeze_valid h py x.2 x.2 (fun _ => x.2)
  have a := ((f.apply ⟨true, t⟩ false).sub (s.slack_sound ⟨true, t⟩ _ f)) (.stress μ ν)
  refine ⟨a.supp (p := p) (x := x.1) ?_, trivial⟩
  rw [Pi.sub_apply, Pi.sub_apply, ← Room.run, s.run_stress, add_sub_cancel_right,
    ite_eq_left (by rfl)]
  exact nonzero

lemma mend_supp (h : s.Valid y) (py : Price q y) (i a b p z)
    (nonzero : t.mend s.z y.1 y.2.1 i a b p z ≠ 0) : (s.layout.M i).fits p z := by
  have f := s.freeze_valid h py z.1.2 z.2.2 (fun j => if j = d.part i then z.2.2 else z.1.2)
  have k := ((f.apply ⟨false, t⟩ false).sub (s.slack_sound ⟨false, t⟩ _ f)) (.miss i a b)
  have fits := k.supp (p := p) (x := (z.1.1, z.2.1)) (by
    rw [Pi.sub_apply, Pi.sub_apply, ← Room.run, s.run_miss, add_sub_cancel_right]
    exact nonzero)
  exact ⟨⟨fits.1, trivial⟩, fits.2, trivial⟩

end Stage
end

/-! ## Manufacturing the album

Non-uniform first in the dimension and ready reference. For all
high enough precisions (the vanishing order is already controlled)
and any stencil, we can get the rotor or rotors with the active
service guarantee. The budget will be set *after* this construction.
-/

noncomputable section
open ZoomCalc Place Symbol Stencil Minor Filter

variable [Boards] {d : Dim} {k : Kind}

lemma refMap_eq (v : d.Voice k ℝ) :
    refMap (board d k).fuel v = Symbol.subst (Symbol.head v) := by
  unfold refMap Symbol.subst
  congr 1
  funext i
  cases i
  · simp [refSlot, Board.values, MvPolynomial.aeval_eq_eval]
    rfl
  · rfl

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FrameTheory] [Chirp] [Minor.Theory] {v : d.Voice k ℝ}

theorem eventually_cut (hv : ReadyVoice v) (stress : Bool) (h : stress → k = .loom) :
    ∀ᶠ H in atTop, ∀ t : Tailor d k, Nonempty (Cut ⟨stress, t⟩ H) := by
  obtain ⟨n, produce⟩ := Minor.Theory.make FrameTheory.copattern _ (Symbol.matrix d k stress) v
    hv.hum hv.fuel (by rw [refMap_eq]; exact hv.plane stress h)
  filter_upwards [eventually_ge_atTop ((65 * n + 2) * 4)] with H big t
  let u : System d k := ⟨stress, t⟩
  obtain ⟨r, hr, e, a, key⟩ := produce _ _ (schur u (emblem u)) (2 * H)
  obtain ⟨c, service⟩ := serves _ _ _ _ key
  exact ⟨⟨r, hr, e.symm ▸ big, c, service⟩⟩

theorem eventually_album (hv : ReadyVoice v) :
    ∀ᶠ H in atTop, ∀ t : Tailor d k, Nonempty (Album t H) := by
  let g (i : Fin 2) := decide (i = 1 ∧ k = .loom)
  filter_upwards [eventually_all.mpr (fun i => eventually_cut hv (g i)
    (fun b => (of_decide_eq_true b).2))] with H h t
  exact ⟨⟨g, ⟨0, by simp [g]⟩, fun hk => ⟨1, by simp [g, hk]⟩, fun i => (h i t).some⟩⟩

end
end Rows
end

noncomputable section
open ZoomCalc Ultra

/-! ## Order of choices

In a prototype dimension and given the appropriate references,
we first have **vanishing order independent of tail**, thus may
fix the precision (the thresholds in `eventually_album`).
Then a ticket and tails for this precision; then solvers and
placement tests; and hence a total budget.
-/

open Filter Place Symbol Taylor Rows Place.Voltage Minor

variable [Boards] [FrameTheory]

/-- Static campaign. -/
structure AxialPlan (d : Dim) where
  H : ℕ
  pos : 0 < H
  ticket : Ticket
  enter : ℕ
  suitable : Suitable d.freq ticket enter
  square : Tailor d .square
  loom : Tailor d .loom
  left : ℕ
  right : ℕ
  sq : Tickets d.freq H ticket square left
  lo : Tickets d.freq H ticket loom right
  cloth : Rows.Album square H
  fabric : Rows.Album loom H

def AxialPlan.cost {d} (p : AxialPlan d) : ℕ :=
  p.H + p.ticket.fee + p.enter + p.left + p.right + p.cloth.budget + p.fabric.budget

/-- Campaign budget as a function only of the dimension. -/
class Trunk where
  budget : Dim → ℕ
  run (d : Dim) :
    0 < d.freq → (∃ v : d.Voice .square ℝ, ReadyVoice v) →
      (∃ v : d.Voice .loom ℝ, ReadyVoice v) →
      ∃ p : AxialPlan d, p.cost ≤ budget d

@[instance_reducible] def makeTrunk [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [Chirp] [Minor.Theory] [Taylor.Theory] : Trunk := by
  classical
  refine ⟨fun d => if h : Nonempty (AxialPlan d) then h.some.cost else 0, ?_⟩
  rintro d hd ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨H, hH, v, w⟩ := ((eventually_gt_atTop 0).and
    ((eventually_album hv).and (eventually_album hw))).exists
  obtain ⟨t, ⟨a, ha⟩, tails⟩ := Taylor.Theory.run d.freq H hd
  obtain ⟨s, b, sq⟩ := tails d .square
  obtain ⟨l, c, lo⟩ := tails d .loom
  have h : Nonempty (AxialPlan d) :=
    ⟨⟨H, hH, t, a, ha, s, l, b, c, sq, lo, (v s).some, (w l).some⟩⟩
  exact ⟨h.some, by simp [h]⟩

/-! ## Planning the design -/

variable [Request] [Trunk]

class Thesis [Design] : Prop where
  budget : Trunk.budget dims ≤ c 16

namespace Trunk
open scoped DesignGate

@[design_gate]
theorem thesis : DesignGate Thesis := by
  let f (n m r : ℕ) :=
    if h : 40000 ≤ 4 * m ∧ 0 < r then Trunk.budget ⟨n, 4 * m, r, h.1, h.2⟩ else 0
  refine (DesignGate.earlier (q := 16) (by decide) (fun v => f (v 13) (v 14) (v 15))).mono ?_
  intro _ h
  have wide : 40000 ≤ 4 * c 14 ∧ 0 < c 15 := ⟨dims.big, dims.lanes_pos⟩
  rw [Slot.before_eq (by decide) (by decide), Slot.before_eq (by decide) (by decide),
    Slot.before_eq (by decide) (by decide)] at h
  unfold f at h
  rw [dite_eq_left wide] at h
  exact ⟨h⟩

variable [Rack] [Design] [Thesis] [Boost]

theorem canPlan : ∃ p : AxialPlan dims, p.cost ≤ c 16 :=
  let ⟨p, h⟩ := Trunk.run dims (c_pos (q := 13) (by decide))
    ⟨_, Boost.ready (.inl rfl)⟩ ⟨_, Boost.ready (.inr rfl)⟩
  ⟨p, h.trans Thesis.budget⟩

def plan : AxialPlan dims := canPlan.choose

theorem cost : plan.cost ≤ c 16 := canPlan.choose_spec

theorem paid : plan.cloth.budget ≤ c 17 ∧ plan.fabric.budget ≤ c 17 := by
  have h := cost
  unfold AxialPlan.cost at h
  have b : c 16 < c 17 := (Slot.lt_step _).trans_le
    (c_step (by decide) (by decide) (by decide))
  omega

/-! ## Placement diagnostics -/

/-- Four rotor tests, plus a Killing test. -/
@[instance_reducible] def battery : Touch.Battery where
  tests := Killing.test ::
    (List.ofFn (fun i => (plan.cloth.rotors i).test) ++
      List.ofFn (fun i => (plan.fabric.rotors i).test))

theorem power : @Killing.Power _ _ battery :=
  letI := battery
  ⟨List.mem_cons_self ..⟩

variable [Chirp] [Minor.Theory]

@[instance_reducible] def ingot : Ingot where
  storm g cash := ⟨Rotor.tempest plan.fabric.rotors g cash, Rotor.tempest plan.cloth.rotors g cash⟩
  valid _ _ := ⟨Minor.Theory.valid _ _ _ (fun i =>
    (plan.fabric.budget_le i).1.trans paid.2), Minor.Theory.valid _ _ _ (fun i =>
    (plan.cloth.budget_le i).1.trans paid.1)⟩
  readable _ _ h k := ⟨Minor.Theory.readable _ _ _ h k, Minor.Theory.readable _ _ _ h k⟩

/-! ## Transmission -/

@[instance_reducible] def spire [ArcTheory] [ElemTheory] :
    @Spire _ _ _ _ ingot battery := by
  letI := ingot
  letI := battery
  have h := cost
  unfold AxialPlan.cost at h
  exact {
    H := plan.H
    pos := plan.pos
    bound := by omega
    ticket := plan.ticket
    fee := by omega
    suitable := ⟨_, by omega, plan.suitable⟩
    square := plan.square
    loom := plan.loom
    square_tickets := ⟨_, by omega, plan.sq⟩
    loom_tickets := ⟨_, by omega, plan.lo⟩
    square_wages := plan.cloth.wages (proj := Storm.square) plan.pos (fun _ _ => rfl)
      (fun i => List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_ofFn.mpr ⟨i, rfl⟩))) paid.1
    loom_wages := plan.fabric.wages (proj := Storm.loom) plan.pos (fun _ _ => rfl)
      (fun i => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_ofFn.mpr ⟨i, rfl⟩))) paid.2
    pay_supp t hs _ _ _ _ a b c p q r :=
      (stage hs).pay_supp t (y := (_, _, _)) ⟨a, b, c⟩ ⟨p, q, r⟩
    mend_supp t hs _ _ _ a b p q :=
      (stage hs).mend_supp t (y := (_, _, 0)) ⟨a, b, Layout.firm_bulk _ |>.zero⟩ ⟨p, q, .zero⟩ }

end Trunk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Elastic.makeTrunk
  SmoothBranching.ADS.Ext.D.E.Elastic.Trunk.battery
  SmoothBranching.ADS.Ext.D.E.Elastic.Trunk.power
  SmoothBranching.ADS.Ext.D.E.Elastic.Trunk.ingot
  SmoothBranching.ADS.Ext.D.E.Elastic.Trunk.spire

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
