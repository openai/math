module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Pulse.Instantaneous
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.CompileConsole
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Pulse

variable [Params] [HarmonicTransfer.FarApart]
namespace Studio

/-!
## Printing the pulse programs

There are two of them, for each wire.

* Actor: renders with the play tests, with lead `shape.play`
  times the sending-side binomial term.
* Sensor: renders with the listen tests (polar of the displacement
  read tests, shifted), with lead `shape.hear` times the return-side
  binomial term.

At the level of the raw Duo programs this is by inspection of
their slot layout. The rendered leads are then processed by the
instantaneous version of command reduction, which is exactly how
both sides of the gate are defined.
-/

section
open Lantern

omit [Params] [HarmonicTransfer.FarApart] in
private lemma instant (L : Lantern) (a : 𝓡)
    (u : AsymptoticVector3 → AsymptoticVector3) (c : FieldOn Duo) (x) :
    L.cmd a u c (a, x) = (L (a, x)).attack (u x) (c (a, x)) := by
  have lag (l : Lamp) : l.lag 0 = 0 := by simp [Lamp.lag, wedge, termR]
  have zero (S) : L.carry a S (a, x) = 0 := by simp [carry, passive]
  simp [cmd, bloom, red, zero, lag, crown, traceCost, birth, Lamp.attack]

lemma Paints.cmd {r : Studio} {l : r.Leaf} {P : Tests}
    {c : FieldOn Duo}
    {R : AsymptoticVector3 → Duo} {w : 𝓡 → 𝓡}
    (h : r.Paints l P c (fun s x => w s • R x))
    {a} (ha : a ∈ r.b.U) (qa : r.Quiet a)
    (d : Station) :
    r.Paints l P (r.g.L.cmd a (r.dir d) c)
      (fun s x => w s • (r.g.shot (r.center l)).lead (r.dir d) R x) := by
  intro x hx
  have p := Performs.cmd.render ha qa (r.cloudyGuide hx (r.day.basic d)) (h x hx)
  refine p.lead ?_
  intro s _
  beta_reduce
  rw [instant, Lamp.attack_smul]
  rfl
end

/-! ### Shared printing template for both programs

A term contributes on its own slot, and slots are disjoint.
On the leaf being rendered a program is only active when the
wire indices match (hence the factor `lit`).
-/

section
variable (p : Studio)
def mark (i : p.ι) (e : Repeat) : p.Slot := ((i, e.1), e.2)

section
variable (s : 𝓡 → 𝓡) (w : Copy → 𝓡) (R : p.Leaf → AsymptoticVector3 → Duo)

/-- One pulse. -/
def dab (i : p.ι) (e : Repeat) (y : Event) : Duo :=
  (w e.2 * s ((p.slot (p.mark i e)).rev y.1)) • R (i, e.1) y.2

/-- Program per wire, before passing through the plane machinery. -/
def ink (i : p.ι) (y : Event) : Duo :=
  total (fun e => p.dab s w R i e y)
end

variable {p} {s : 𝓡 → 𝓡} {w : Copy → 𝓡} {R : p.Leaf → AsymptoticVector3 → Duo}
  {i : p.ι} {y : Event}

variable (hs : PulseShape s)
include hs

private lemma dab_slot {e} (n : p.dab s w R i e y ≠ 0) :
    y.1 ∈ (p.slot (p.mark i e)).active :=
  (p.slot _).rev_pulse (Classical.byContradiction fun h =>
    n (by simp [dab, hs.zero _ h]))

lemma ink_support (n : p.ink s w R i y ≠ 0) :
    ∃ e, y.1 ∈ (p.slot (p.mark i e)).active ∧ R (i, e.1) y.2 ≠ 0 := by
  obtain ⟨e, ne⟩ := exists_of_total n
  exact ⟨e, dab_slot hs ne, fun e => ne (by simp [dab, e])⟩

private lemma ink_other {j : p.Slot} (h : y.1 ∈ (p.slot j).span) (ne : i ≠ j.1.1) :
    p.ink s w R i y = 0 := by
  by_contra n
  obtain ⟨e, he, -⟩ := ink_support hs n
  cases p.uniq ((p.slot _).sub he) h
  exact ne rfl

private lemma ink_here {e} (h : y.1 ∈ (p.slot (p.mark i e)).span) :
    p.ink s w R i y = p.dab s w R i e y := by
  refine total_single e ?_
  intro e' ne
  by_contra n
  exact ne (congrArg (fun u => (u.1.2, u.2)) (p.uniq ((p.slot _).sub (dab_slot hs n)) h))

private lemma ink_wave {x}
    (reg : RegularOn (fun t => p.ink s w R i (t, x)) p.b.U) :
    p.Wave (fun t => p.ink s w R i (t, x)) := by
  refine .make ?_ ?_
  · intro t _ q
    by_contra n
    obtain ⟨e, he, -⟩ := ink_support hs n
    exact q _ he
  rintro ⟨⟨k, b⟩, d⟩
  by_cases e : i = k
  · subst k
    let j := p.mark i (b, d)
    have a := (p.beat_of_shape j hs).smul (.const (w d))
    have c := a.linear ((LinearMap.lsmul 𝓡 Duo).flip (R (i, b) x))
    exact c.of_eq reg (fun t h => ink_here (e := (b, d)) hs h)
  · exact Loop.Beat.zero.of_eq reg (fun t h => ink_other hs h e)

section
omit hs
open Classical in
def lit {p : Studio} (i : p.ι) (l : p.Leaf) : 𝓡 := if i = l.1 then 1 else 0

lemma hit (l : p.Leaf) : lit l.1 l = 1 := ite_eq_left rfl

lemma miss {l : p.Leaf} (h : i ≠ l.1) : lit i l = 0 := ite_eq_right h
end

private lemma ink_live (l : p.Leaf) (d : Copy) {t} (ht : t ∈ unitTime) (x) :
    p.ink s w R i (p.whenOn l d t, x) =
      w d • ((s t * lit i l) • R l x) := by
  rw [whenOn]
  have h := (p.slot (l, d)).run_span.mpr ht
  by_cases e : i = l.1
  · subst i
    rw [hit, mul_one, ink_here (e := (l.2, d)) hs (by exact h)]
    simp [dab, mark, mul_smul, slot]
  · rw [miss e, ink_other hs h e]
    simp

lemma paints_ink (l : p.Leaf) {P : Tests}
    (reg : RegularOn (p.ink s w R i) p.b.dom)
    (hw : P.Fits w 1) :
    p.Paints l P (p.ink s w R i)
      (fun t x => (s t * lit i l) • R l x) := by
  intro x hx
  refine ⟨ink_wave hs (reg_column reg hx), ?_⟩
  intro t ht
  simp only [ink_live hs l _ ht]
  let X := (s t * lit i l) • R l x
  have a : P.Fits (fun d => w d • X) ((1 : 𝓡) • X) :=
    hw.linear ((LinearMap.lsmul 𝓡 Duo).flip X)
  rwa [one_smul] at a
end

/-! ### Cost of printing

Both play and hear weights fit in F^1.601.
-/

section
variable (p : Studio)

private lemma playWeight_le : ‖playWeight‖ ≤ peak 1.601 := by
  rw [norm_cpowN]
  tfast

private lemma hearWeight_le (d) : ‖hearWeight d‖ ≤ peak 1.601 := by
  rw [hearWeight, norm_div, norm_mul, norm_cpowN, norm_pow, norm_depth]
  exact (div_le_div_of_nonneg_right (norm_mass d) (by positivity)).trans (by tfast)

variable {s : 𝓡 → 𝓡}

private lemma jet (hs : PulseShape s) (j t) :
    JetBound (finalPace t) (fun t => s ((p.slot j).rev t)) t 1 := by
  by_cases h : t ∈ (p.slot j).span
  · let d := (p.slot j).width
    have form x : (p.slot j).rev x = -(p.slot j).dawn / d + d⁻¹ * x := by
      unfold Bell.rev; dsimp [d]; ring
    simp_rw [form]
    refine (hs.jet _).comp_affine_one _ _ ?_
    intro x hx
    have b : ‖x‖ ≤ (cost 697)⁻¹ := by
      have n : hand 14 < t := lt_of_lt_of_le (hand_strictMono (by norm_num))
        (p.slot_strip j h).1
      rcases hx with h|h|h
      · exact False.elim (n.not_ge h.1)
      · exact h.2
      · exact h.2
    change ‖d⁻¹ * x‖ ≤ _
    dsimp [d]
    rw [norm_mul, norm_inv, p.width]
    exact (inv_mul_le_one₀ (Real.exp_pos _)).mpr (b.trans (by tfast))
  · have c : IsClosed (p.slot j).span := isClosed_Icc
    refine ((JetBound.const 0).mono (by simp)).congr
      (eventually_of_mem (c.isOpen_compl.mem_nhds h) (fun _ n =>
        hs.zero _ (fun e => n ((p.slot j).sub ((p.slot j).rev_pulse e)))))

private lemma dab_shape (hs : PulseShape s) :
    Bill ((printRate p.v).box p.v.b) (fun j y => s ((p.slot j).rev y.1)) 1 := by
  apply Bill.clock (f := fun j t => s ((p.slot j).rev t))
  have w : Store p.v.b.U (fun j t => (p.slot j).rev t) :=
    (((Store.const .id).sub p.dawn_var.store).joint.div
      p.width_var.store.joint (fun _ _ => (p.slot _).pos.ne'))
  have h := (Store.const hs.reg).comp w (fun _ _ _ => trivial)
  exact ⟨h, fun j => .of_cjet rfl (h.slice j) zero_le_one (fun t _ _ => p.jet hs j t)⟩

lemma bill_ink
    {w : Copy → 𝓡} {R : p.Leaf → AsymptoticVector3 → Duo}
    (hs : PulseShape s) (hw : Varies w) (b : ∀ i, ‖w i‖ ≤ peak 1.601)
    (r : Bill ((printRate p.v).spatial p.v.b.Ω) R (cost 675)) :
    Bill ((printRate p.v).box p.v.b) (p.ink s w R) (peak 1.602) := by
  have e : Change (fun j : p.ι × Repeat => p.mark j.1 j.2) :=
    (Change.id.fst.prod Change.id.snd.fst).prod Change.id.snd.snd
  have c := (Bill.varies (hw.pull e.snd) (fun _ => b _)).mul ((p.dab_shape hs).pull e)
  have a := (c.smul (r.static.pull e.fst)).total p.board.isOpen
  exact a.mono ((mul_le_of_le_one_left (by positivity) size_repeat.le).trans (by tfast))
end

/-! ### Actor and sensor -/

variable (s : Studio)
abbrev src (i) := s.dir (s.C.src i)
abbrev dst (i) := s.dir (s.C.dst i)
def shot (i) := s.g.shot (s.C.time i)

def pre (l : s.Leaf) := (s.shot l.1).binPre (s.C.pre l.1) (s.C.axis l.1) l.2
def post (l : s.Leaf) :=
  (s.shot l.1).binPost (s.C.post l.1) (s.C.axis l.1) (s.C.degree l.1) l.2

/-- Wire Duo programs for pulsed actor and pulsed sensor. -/
def play := s.ink s.shape.play (fun _ => playWeight) s.pre
def hear := s.ink s.shape.hear hearWeight s.post

/-- Reduced tensor versions. -/
def actor (i) := s.g.L.cmd start (s.src i) (s.play i)
def sensor (i) := s.g.L.cmd finish (s.dst i) (s.hear i)

/-- Sensor returns. -/
def readback (Y : FieldOn AsymptoticVector3) (i) :=
  s.g.listen start finish (s.sensor i) Y

/-! ### Cost, timing and support -/

omit [HarmonicTransfer.FarApart] in
private lemma powers {ι : Type} [Index ι] {b : Box AsymptoticVector3}
    {f : ι → AsymptoticVector3 → 𝓡} {n : ι → ℕ}
    (hf : Bill b f (cost 545)) (hn : Select n) (m : ∀ i, n i ≤ 4) :
    Bill b (fun i x => f i x ^ n i) ((cost 545) ^ 4) where
  store := hn.store (f := fun k i x => f i x ^ k) (fun k => hf.store.joint.pow k)
  tab i := ((hf.tab i).pow _).mono (pow_le_pow_right₀ (one_le_cost _) (m i))

lemma shotOK (i) : (s.shot i).OK s.b.Ω := s.vie.shot (s.decision i)

private lemma arm :
    Bill ((printRate s.v).spatial s.b.Ω)
      (fun l : s.Leaf => fun x => s.C.axis l.1 ⬝ᵥ (s.shot l.1).Y x) (cost 545) := by
  have y := (Bill.const (s.day.rate.Y.restrict Rates.cloudy_print.box)).atTime
    s.graph.time_var s.decision (fun i => span_wide (s.graph.decision i).span)
  have c := (Bill.varies s.graph.axis_var s.graph.axis).dot y
  rw [one_mul] at c
  exact c.pull Change.id.fst

lemma bill_pre : Bill ((printRate s.v).spatial s.b.Ω) s.pre (cost 675) := by
  have a := powers s.arm.neg (Change.id.snd.select.map Fin.val)
    (fun i => Nat.le_of_lt_succ i.2.isLt)
  exact (a.smul ((s.graph.bill_pre.restrict (Rates.base (v := s.v)).spatial).pull
    Change.id.fst)).mono (by tfast)

lemma bill_post : Bill ((printRate s.v).spatial s.b.Ω) s.post (cost 675) := by
  have e : Select (fun l : s.Leaf => (s.C.degree l.1, l.2.val)) :=
    (s.graph.degree_var.pull Change.id.fst).prod (Change.id.snd.select.map _)
  have a := powers s.arm (e.map (fun l => l.1 - l.2))
    (fun _ => (Nat.sub_le ..).trans (s.graph.degree _))
  have m := (Bill.varies (e.varies (fun l => (l.1.choose l.2 : 𝓡)))
    (fun _ => IsUltrametricDist.norm_natCast_le_one ..)).mul a
  exact (m.smul ((s.graph.bill_post.restrict (Rates.base (v := s.v)).spatial).pull
    Change.id.fst)).mono (by tfast)

lemma bill_play : Bill ((printRate s.v).box s.b) s.play (peak 1.602) :=
  s.bill_ink s.shape.play_shape (.const playWeight) (fun _ => playWeight_le) s.bill_pre

lemma bill_hear : Bill ((printRate s.v).box s.b) s.hear (peak 1.602) :=
  s.bill_ink s.shape.hear_shape hearWeight_var hearWeight_le s.bill_post

lemma pre_support (l) : Inside s.b.Ω s.v.Q (s.pre l) :=
  fun x hx ne => s.graph.pre_support l.1 x hx (fun e => ne (by simp [Studio.pre, Shot.binPre, e]))

lemma post_support (l) : Inside s.b.Ω s.v.Q (s.post l) :=
  fun x hx ne => s.graph.post_support l.1 x hx (fun e => ne (by simp [Studio.post, Shot.binPost, e]))

lemma play_on {i} {p : Event} (hx : p.2 ∈ s.b.Ω) (n : s.play i p ≠ 0) :
    p.2 ∈ s.v.Q ∧ s.before i + gap 697 < p.1 := by
  obtain ⟨e, m, y⟩ := ink_support s.shape.play_shape n
  exact ⟨s.pre_support _ _ hx y, (s.slot_guard ((s.slot _).sub m)).1⟩

lemma hear_on {i} {p : Event} (hx : p.2 ∈ s.b.Ω) (n : s.hear i p ≠ 0) :
    p.2 ∈ s.v.Q ∧ p.1 < s.after i - gap 697 := by
  obtain ⟨e, m, y⟩ := ink_support s.shape.hear_shape n
  exact ⟨s.post_support _ _ hx y, (s.slot_guard ((s.slot _).sub m)).2⟩

lemma play_support (i) : s.b.Holds s.v.Q (s.play i) :=
  fun _ _ _ hx n => (s.play_on hx n).1

lemma hear_support (i) : s.b.Holds s.v.Q (s.hear i) :=
  fun _ _ _ hx n => (s.hear_on hx n).1

lemma bill_actor : Bill ((printRate s.v).box s.b) s.actor (peak 1.603) :=
  (s.day.bill_cmd s.venue.pose Rates.cloudy_print start_wide s.graph.src_var s.bill_play).mono
    (by tfast)

lemma bill_sensor : Bill ((printRate s.v).box s.b) s.sensor (peak 1.603) :=
  (s.day.bill_cmd s.venue.pose Rates.cloudy_print finish_wide s.graph.dst_var s.bill_hear).mono
    (by tfast)

lemma holds_actor (i) : s.b.Holds s.v.Q (s.actor i) :=
  (s.day.cmd start_wide (s.C.src i)).holds (s.play_support i)

/-! ### Rendering -/

lemma paints_play (i l) :
    s.Paints l playLevel (s.play i)
      (fun t x => (s.shape.play t * lit i l) • s.pre l x) :=
  paints_ink s.shape.play_shape l (s.bill_play.tab i).reg playWeight_fit

lemma paints_actor (i l) :
    s.Paints l playLevel (s.actor i)
      (fun t x => (s.shape.play t * lit i l) •
        (s.shot l.1).lead (s.src i) (s.pre l) x) :=
  (s.paints_play i l).cmd s.start_mem s.start_quiet (s.C.src i)

/-- Leading reduced sensing tensor; only lit on this wire. -/
def returnLead (i) (l : s.Leaf) (x) :=
  lit i l • (s.shot l.1).lead (s.dst i) (s.post l) x

lemma paints_sensor (i l) :
    s.Paints l hearLevel (s.sensor i)
      (fun t x => s.shape.hear t • s.returnLead i l x) := by
  have a := paints_ink s.shape.hear_shape l (s.bill_hear.tab i).reg hearWeight_fit
  have h := a.cmd s.finish_mem s.finish_quiet (s.C.dst i)
  simp only [mul_smul] at h
  exact h

lemma wave_sensor (i) : ∀ x ∈ s.b.Ω, s.Wave (fun t => s.sensor i (t, x)) :=
  fun x hx => (s.paints_sensor i (i, 0) x hx).wave

lemma fresh (l : s.Leaf) :
    Source s.b.Ω ((s.shot l.1).lead (s.src l.1) (s.pre l)) :=
  have c := (s.shotOK l.1).hose_lead s.board.openΩ (s.day.tab_dir (s.C.src l.1)).reg
  ⟨c.reg (s.bill_pre.tab l).reg, s.v.Q, s.venue.law, s.venue.cover.trans s.venue.workspace,
    c.inside s.venue.law.isClosed (s.pre_support l)⟩

/-!
## The compiled panel

The panel has one column per wire and one per delivery.

* Wire column contribution: the scaled wire pulse. It needs
  to hear all other wires feeding into this one, besides the
  ordinary sensor and signal-reading. So the wire sensor
  program will add those other wires' pulse sensors, appropriately
  scaled.
* Delivery column: it only needs to hear the wire being tapped.

Space and timing here are the reason for the channel connectivity
and scheduling rules. Also recall we taper deliveries; through
the wire column contributions **no** taper will be needed.

Below we verify panel requirements, then the interface: combined
panel delivery is exactly the sliced delivery (with gate returns
defined to be the pulse readings) plus the scaled pulses.
-/

/-- The wire sensor also hears other wires, according to the mix coefficients.
Each of these hearings takes place at the wire's destination; if routed,
this will agree with our wire's source station. -/
def track (i j) (p : Event) := s.C.mix i j p.2 • s.hear j p

def chorus (i) (p : Event) := s.C.sense i p + total fun j => s.track i j p

def input : s.ι ⊕ s.κ → FieldOn Duo :=
  Sum.elim s.chorus (fun k => s.hear (s.C.taps k))

def port := Sum.elim s.C.src s.C.endStation

def speech (i) := s.g.L.script start (s.src i) (s.play i)

/-- TF plane programs for the compiled law. -/
def panel : Panel (s.ι ⊕ s.κ) s.σ where
  station := s.port
  focus := Sum.elim s.before (fun k => s.after (s.C.taps k))
  sensor i := s.g.L.script finish (s.dir (s.port i)) (s.input i)
  actor := Sum.elim s.speech (s.C.finalScript s.r)
  pin := Sum.elim s.C.pin (fun _ _ _ => 0)

lemma station_var : Select s.port :=
  s.graph.src_var.sum_elim s.graph.end_var

private lemma input_support (i) : s.b.Holds s.v.Q (s.input i) := by
  cases i with
  | inr k => exact s.hear_support (s.C.taps k)
  | inl i =>
    exact (s.graph.sense_support i).add (.total fun j =>
      (s.hear_support j).smul (fun p => s.C.mix i j p.2))

private lemma input_guard {p} (hp : p ∈ s.b.slab wide) {i} (n : s.input i p ≠ 0) :
    p.1 < s.panel.focus i - gap 697 := by
  cases i with
  | inr k => exact (s.hear_on (i := s.C.taps k) hp.2 n).2
  | inl i =>
    by_cases a : s.C.sense i p = 0
    · change s.chorus i p ≠ 0 at n
      rw [chorus, a, zero_add] at n
      obtain ⟨j, n⟩ := exists_of_total n
      rw [track, smul_ne_zero_iff] at n
      exact (s.hear_on hp.2 n.2).2.trans (sub_lt_sub_right
        (s.order (s.graph.connect i j _ hp.2 n.1).2.2) _)
    · exact (s.graph.reads i p hp a).2.trans_le (s.read_guard i)

lemma tracks :
    Bill ((printRate s.v).box s.b) (Function.uncurry s.track) (cost 674 * peak 1.602) :=
  ((s.graph.bill_mix.restrict (Rates.base (v := s.v)).spatial).static.restrict
    Rates.to_print.box).smul (s.bill_hear.pull Change.id.snd)

lemma bill_input :
    Bill ((printRate s.v).box s.b) s.input (peak 1.603) := by
  have a := (s.graph.bill_sense.restrict (Rates.base (v := s.v)).box).restrict Rates.to_print.box
  have z := a.add (s.tracks.total s.board.isOpen)
  refine (z.mono (max_le (by tfast) ?_)).sum_elim
    ((s.bill_hear.pull s.graph.taps_var).mono (by tfast))
  exact (mul_le_mul_of_nonneg_right s.graph.wire_size (by positivity)).trans (by tfast)

private lemma bill_pin :
    Bill ((Panel.spec s.v).spatial s.b.Ω) (Function.uncurry s.panel.pin) (cost 697) := by
  classical
  have mark : Select (Sum.elim (fun _ : s.ι => True) (fun _ : s.κ => False)) :=
    (Select.const True).sum_elim (.const False)
  have t := (mark.pull Change.id.fst).bill_ite
    (s.graph.bill_pin.pull (((Change.id.sum_elim s.graph.taps_var).comp Change.id.fst).prod
      Change.id.snd)) (Bill.zero.mono (Real.exp_pos _).le)
  have z := (t.restrict (Rates.base (v := s.v)).spatial).restrict Rates.panel.spatial
  refine (z.mono (by tfast)).congr s.board.openΩ.isOpen ?_
  rintro (⟨i|k, r⟩) x hx <;> simp [Function.uncurry, panel]

private lemma mic : s.panel.Program s.v s.r s.panel.sensor where
  bill :=
    ((s.day.bill_script s.venue.pose Rates.cloudy_print finish_wide s.station_var
      s.bill_input).restrict Rates.panel.box).mono (by tfast)
  support i := (s.day.script finish_wide (s.port i)).holds (s.input_support i)
  plane i _ hp := s.day.script_plane hp finish (s.port i) (s.input i)

private lemma amp : s.panel.Program s.v s.r s.panel.actor where
  bill := by
    have a := s.day.bill_script s.venue.pose Rates.cloudy_print start_wide s.graph.src_var s.bill_play
    have b := (s.graph.bill_final s.day).restrict Rates.to_print.box
    exact ((a.mono (by tfast)).sum_elim (b.mono (by tfast))).restrict Rates.panel.box
  support := by
    rintro (i|k)
    · exact (s.day.script start_wide (s.C.src i)).holds (s.play_support i)
    · exact (s.graph.holds_final s.day k).mono s.venue.core
  plane := by
    rintro (i|k) p hp
    · exact s.day.script_plane hp start (s.C.src i) (s.play i)
    · have e := s.day.script_plane hp start (s.C.endStation k) (s.C.act k)
      exact ⟨e.1.smul _, (Matrix.smul_mulVec ..).trans (smul_eq_zero_of_right _ e.2)⟩

private lemma speech_tail {i p} (hp : p ∈ s.b.slab wide) (n : s.speech i p ≠ 0) :
    p.1 < finish - gap 680.9 := by
  let l : s.Leaf := (i, 0)
  have a := Performs.script.render (f := s.play i) (x := p.2) (w := (s.g.L, s.src i))
    s.start_mem s.start_quiet (s.cloudyGuide hp.2 (s.day.scene (s.C.src i)))
    (s.paints_play i l _ hp.2)
  by_contra e
  apply n
  have t := s.venue.wide hp.1
  exact a.wave.mute t (fun j m => e (strip_tail (s.slot_strip j ((s.slot j).sub m))))

theorem panel_ok : s.panel.OK s.v s.r where
  size := by
    rw [Index.size_sum]
    exact le_trans (IsUltrametricDist.norm_add_le_max ..)
      ((max_le s.graph.wire_size s.graph.delivery_size).trans (by tfast))
  signal_size := s.graph.signal_size
  station_var := s.station_var
  focus_var := s.before_var.sum_elim (s.after_var.pull s.graph.taps_var)
  bill_pin := s.bill_pin
  sensor := s.mic
  actor := s.amp
  timing := by
    rintro (i|k)
    · exact strip_timing (s.before_strip i)
    · exact strip_timing (s.after_strip (s.C.taps k))
  sensor_guard i p hp n := by
    obtain ⟨_, hs, z, w⟩ :=
      (s.day.script finish_wide (s.port i)).because (f := s.input i) finish_wide s.venue hp n
    exact (le_trans (le_min hp.1.2 le_rfl) hs.1).trans_lt (s.input_guard z w)
  actor_guard := by
    rintro (i|k) p hp n
    · obtain ⟨_, hs, z, w⟩ :=
        (s.day.script start_wide (s.C.src i)).because (f := s.play i) start_wide s.venue hp n
      have l := (strip_span (s.before_strip i)).1
      exact ⟨after_start (le_add_of_le_of_nonneg l (cpowN_pos _).le) hs
        (s.play_on z.2 w).2, s.speech_tail (i := i) hp n⟩
    · obtain ⟨_, g, t⟩ := s.graph.final_guard s.day (k := k) hp n
      exact ⟨(s.play_guard (s.C.taps k)).trans_lt g, t⟩

/-! ### Interface -/

/-- Pulse-only stress for wire coefficients `f`. -/
def pulseOf (f : s.ι → AsymptoticVector3 → 𝓡) (p : Event) :=
  total fun i => f i p.2 • s.actor i p

/-- Outgoing wire coefficients for a candidate displacement. -/
def outgoing (c : Contest s.σ) (y) := s.C.source s.r.v c y (s.readback y)

def boosted (c) (y) := s.C.mask s.r (s.outgoing c y)

variable {c : Contest s.σ} {y : FieldOn AsymptoticVector3}

lemma holds_pulse (f) : s.b.Holds s.v.Q (s.pulseOf f) :=
  .total fun i => (s.holds_actor i).smul (fun p => f i p.2)

lemma store_readback (hy : RegularOn y s.b.dom) :
    Store s.b.Ω (s.readback y) :=
  s.vie.store_listen s.venue hy s.bill_sensor.store

lemma store_boosted (hc : c.OK) (hy : RegularOn y s.b.dom) : Store s.b.Ω (s.boosted c y) :=
  s.graph.store_mask s.day (s.graph.store_source s.venue s.vie
    (s.graph.bill_instrument s.day).store hc hy (s.store_readback hy))

/-! ### What the wire microphone hears -/

variable (hy : RegularOn y s.b.dom)
include hy

private lemma read_track (i j) {x} (hx : x ∈ s.b.Ω) :
    s.g.readout start finish (s.src i) (s.track i j) y x =
      s.C.mix i j x * s.readback y j x := by
  have d := s.day.cmd finish_wide (s.C.src i)
  have m := s.vie.monitor s.venue hy
  have g := (s.bill_hear.tab j).reg
  have hp : (finish, x) ∈ s.b.dom := ⟨s.venue.wide finish_wide, hx⟩
  refine ((m.congr (d.scale g (s.C.mix i j))).trans
    (s.vie.monitor_scale s.venue hy (d.reg g) _) hp).trans ?_
  change s.C.mix i j x * s.g.readout start finish (s.dir (s.C.src i)) (s.hear j) y x = _
  by_cases z : s.C.mix i j x = 0
  · simp only [z, zero_mul]
  rw [← (s.graph.connect i j _ hx z).1]
  rfl

variable {x : AsymptoticVector3}

private lemma read_chorus (i) (hx : x ∈ s.b.Ω) :
    s.g.readout start finish (s.src i) (s.chorus i) y x =
      s.g.readout start finish (s.src i) (s.C.sense i) y x +
        total fun j => s.C.mix i j x * s.readback y j x := by
  have d := (s.vie.monitor s.venue hy).comp (s.day.cmd finish_wide (s.C.src i)).duct
  have f := (s.graph.bill_sense.tab i).reg
  have g : Store s.b.dom (s.track i) :=
    s.tracks.store.pull ((Change.const i).prod Change.id)
  have hp : (finish, x) ∈ s.b.dom := ⟨s.venue.wide finish_wide, hx⟩
  refine (d.add f (g.reg_total s.board.isOpen) hp).trans ?_
  rw [Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  exact (d.total g hp).trans (congrArg total (funext (fun j => s.read_track hy i j hx)))

private lemma listen_input (i) (hx : x ∈ s.b.Ω) :
    s.g.listen start finish (s.panel.hear s.r i) y x =
      s.g.readout start finish (s.dir (s.port i)) (s.input i) y x := by
  have t := s.day.unscript finish_wide (s.port i) (s.bill_input.tab i).reg
  exact (s.vie.monitor s.venue hy).congr t (x := (finish, x)) ⟨s.venue.wide finish_wide, hx⟩

private lemma inl (i) (hx : x ∈ s.b.Ω) :
    s.panel.value s.r c y (.inl i) x = s.outgoing c y i x := by
  have e := (s.listen_input hy (.inl i) hx).trans (s.read_chorus hy i hx)
  exact (congrArg (· + s.C.external c i x) e).trans (add_right_comm ..)

private lemma inr (k) (hx : x ∈ s.b.Ω) :
    s.panel.value s.r c y (.inr k) x = s.readback y (s.C.taps k) x := by
  have z : s.panel.external c (.inr k) x = 0 := by
    simp [Panel.external, panel, total_zero]
  rw [Panel.value, z, add_zero]
  exact s.listen_input hy (.inr k) hx

/-- From the compiled panel's delivery to the intended operations in
the sliced geometry, plus precisely a pulseOf stress. -/
lemma delivery_eq (hc : c.OK) :
    EqOn (s.panel.delivery s.r c y)
      (s.C.sliced s.r (s.readback y) + s.pulseOf (s.boosted c y)) s.b.dom := by
  intro p hp
  have l := ((s.store_boosted hc hy).static.smul s.bill_actor.store).varies hp
  have g := (s.graph.store_sendOut (s.graph.bill_end s.day).store (s.store_readback hy)).varies hp
  refine Eq.trans ?_ ((total_sum (l.sum_elim g)).trans (add_comm ..))
  unfold Panel.delivery
  refine congrArg total (funext ?_)
  rintro (i|k)
  · have e : s.panel.play s.r (.inl i) p = s.actor i p :=
      s.day.unscript start_wide (s.C.src i) (s.bill_play.tab i).reg hp
    rw [e, s.inl hy i hp.2]
    rfl
  · rw [s.inr hy k hp.2, mul_comm, mul_smul]
    rfl

end Studio

end Pulse
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
