module

public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Stage
import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Discrete
import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Compile
import OAI.MathematicalPhysics.NewtonianGravity.NC.Universal
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Cell
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Processing stage proof

Paper I §§O, Q, ZD. Consider all trials at arrivals of links from the core,
with digital passage successful and listening guard. Their programs are
still varying operands.
To use the discrete matching theorem:

* Make a match task on the whole family, with the setting and bus as input.
* Both seats (up to symmetry) and the stop decisions are then cheap.
* Modify link codecs by the miss translations on the respective sides.
* Match; specializing the program supplied by the match gives landing
  on the requested links.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Filter Problem
open NC (Late Free Cheap)
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-! ## Codec translations -/

namespace Codec

variable {κ α : Type} {D : Three.Dim} {S : Late κ α} {a : α → ℝ}
  {e f : α → Codec D} {d : α → D.Z}

def shift (e : Codec D) (u : D.Z) : Codec D := { e with center := e.center + u }

lemma decode_shift (e : Codec D) (u k Y) :
    (shift e u).decode k Y = e.decode k Y + u :=
  add_right_comm e.center u _

lemma Good.shift (h : Good S a e) (hh : Moderate S.l a (headroom S))
    (hd : Cheap S d ∧ Tiny S.l a d) :
    Good S a (fun i => (e i).shift (d i)) :=
  { h with
    cheap_center := h.cheap_center.add hd.1
    small_center := by
      change Tendsto (fun i => _ • ((e i).center + d i)) _ _
      have h₀ := h.small_center.add (hh.smul_tiny hd.2).tendsto
      simpa only [smul_add, add_zero] using h₀
    goodAt := by
      intro k Y b
      have h' := h.goodAt b
      exact { h' with access := fun u hu => { (h'.access u hu) with } } }

lemma Stretch.shift (h : Stretch S a e f) (d d' : α → D.Z) :
    Stretch S a (fun i => (e i).shift (d i)) (fun i => (f i).shift (d' i)) :=
  { h with }

end Codec

/-! ## Trials -/

/-- Depart at `x` and try processing its arrival at meeting `q.next`.
We take local and execution guarantees into the type for convenience;
ultimately they hold eventually given core and success. -/
structure Trial (P : Problem) where
  q : P.Query
  x : Tile P.D
  core : x ∈ P.link.core q
  listens : q.next.listens (P.link.arrive q x).1.gr.zeta
  success : q.input x ∈ q.next.success
  local_properties : P.link.At q
  executed : P.engine.Executed q.next (q.input x)

variable {P : Problem}

namespace Trial

section
variable (i : Trial P)

-- Arrival; processor input and output. If past stop is requested,
-- `start` includes the translation. Seat is unaffected.
def meeting := i.q.next
def arr := P.link.arrive i.q i.x
def start := i.q.input i.x
def finish := i.q.output i.x

def setting := i.meeting.setting i.start
def bus := i.meeting.bus i.start
def a := i.meeting.a

lemma seat : i.start.1 = i.arr.1 := by
  unfold start Query.input
  split <;> rfl

lemma pass : P.link.Passage i.q i.x :=
  i.local_properties.passage (i.local_properties.sub i.core)
end

/-- Computational context: filter pulled back from departure query,
size parameter from meeting query. -/
def world (P : Problem) : Late P.Outer (Trial P) where
  n i := i.meeting.n
  rate o := o.k.prog
  rate_pos o := o.k.lo_pos _
  rate_le_one o := o.k.lo_le_one _
  inp i := NC.code (i.setting, i.bus)
  outer := P.outer
  fiber o := comap (fun i => i.q.x) o.fiber
  proj i := i.q.o
  small _ := (NC.IsPoly.self.pow 4).mono (Eventually.of_forall fun i => i.executed.operand)
  big o := tendsto_atTop_mono (fun i => i.meeting.c_le_h.trans i.meeting.h_le_n)
    (o.fiber_c.comp tendsto_comap)
  proj_ok o := tendsto_comap.eventually o.fiber_o
  diag := P.outer_diag

lemma eventually_iff {F : Trial P → Prop} :
    (∀ᶠ i in (world P).l, F i) ↔ ∀ᶠ q in P.queries, ∀ i : Trial P, i.q = q → F i := by
  have h : (∀ᶠ i in (world P).l, F i) ↔ ∀ᶠ x in P.run, ∀ i : Trial P, i.q.x = x → F i := by
    rw [eventually_run, (world P).eventually_l]
    exact eventually_congr (Eventually.of_forall fun _ => eventually_comap)
  rw [h, P.eventually_queries]
  exact eventually_congr (Eventually.of_forall fun _ =>
    ⟨fun h _ i e => h i (congrArg Query.x e), fun h i e => h i.q.i i (by rw [← e])⟩)

lemma here : Here (world P) meeting where
  outer := le_rfl
  rate := rfl
  tendsto_fiber := Eventually.of_forall fun _ => tendsto_comap
  depth := Eventually.of_forall fun _ =>
    ⟨0, Eventually.of_forall fun _ => le_of_eq (congrArg _ (sub_self _))⟩

lemma free : Free (world P) (fun i => (i.setting, i.bus)) := Free.inp

lemma headroom : Moderate (world P).l a (Codec.headroom (world P)) := by
  have h : ∀ᶠ k in Three.hierarchy, k.prog ≤ k.A := by knobs
  refine moderate_iff.mpr ⟨1, ?_⟩
  filter_upwards [(P.query_k.comp here.query).eventually h] with i hi
  rw [pow_one, Codec.headroom, Real.norm_of_nonneg (Real.rpow_nonneg ((world P).L_pos _).le _)]
  exact (Real.rpow_le_rpow_of_exponent_le i.meeting.one_le_L hi).trans
    ((le_abs_self i.a).trans (abs_le_scaleBar _))

lemma sep : Separated (world P).l a (world P).L :=
  P.sep_a_L.comp_tendsto here.query

def task (h : P.GoodDigital) : Task P.D (world P) where
  knobs := Outer.k
  virtual o := P.cpu o.k
  settings := setting
  bus := bus
  a := a
  rate := rfl
  grid := (Three.tendsto_knob_hi _).comp P.outer_k
  universal := P.outer_k.eventually h.virtual
  operand := EventuallyEq.refl ..
  subscale := sep.subscale
  headroom := headroom

/-! ## Stops -/

lemma drift (h : P.GoodDigital) :
    Tiny (world P).l (world P).L (fun i => i.finish.1 - i.arr.1) :=
  (h.drift here.query (Eventually.of_forall fun i => i.success)).congr <|
    Eventually.of_forall fun i => congrArg (i.finish.1 - ·) i.seat

lemma observe (h : P.GoodDigital) (l : P.Listens) :
    Observed (world P) meeting (fun i => i.arr.1) ∧
    Observed (world P) meeting (fun i => i.finish.1) := by
  rw [← show (fun i : Trial P => i.start.1) = (fun i => i.arr.1) from funext seat]
  exact h.read (x := start) l here
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall success)
    (Eventually.of_forall fun i => by rw [i.seat]; exact i.listens)
    free.fst free.snd

variable {c : Trial P → Seat P.D.p P.D.d}

lemma cheap_zeta (h : Observed (world P) meeting c) :
    Cheap (world P) (fun i => (c i).gr.zeta) :=
  h.rep.fst.fst.snd.snd

private lemma zeta_bound {d : ℕ} {g : Gr d} (hg : g.dye ∈ Set.Icc 0 1)
    {z : ℝ} (hz : |g.zeta - z| < 0.01) :
    |z - 1| ≤ 0.02 := by
  unfold Gr.dye Gr.width at hg
  est [hg.1, hg.2, hz]

/-- The margin at arrival suffices also at the output seat. -/
lemma guard (hc : Tiny (world P).l (world P).L (fun i => c i - i.arr.1)) :
    ∀ᶠ i in (world P).l, |(c i).gr.zeta - 1| ≤ 0.02 ∧
      Predict.Clear i.meeting.cuts (c i).gr.zeta i.meeting.L⁻¹ := by
  have he : Tiny (world P).l a (fun i => |i.arr.1.gr.zeta - (c i).gr.zeta|) :=
    hc.symm.fst.fst.snd.snd.norm.scale sep.subscale
  filter_upwards [he.tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 0.01 by est)),
    tiny_iff.mp (he.add sep) 1, (world P).tendsto_L.eventually (eventually_ge_atTop 2)]
    with i he hb hL
  refine ⟨zeta_bound i.pass.dst.score he, i.pass.dst.clear.move ?_⟩
  rw [pow_one, scaleBar, abs_of_pos ((world P).L_pos _), max_eq_left hL] at hb
  exact (le_abs_self _).trans (hb.trans (inv_anti₀ i.meeting.a_pos
    ((le_abs_self _).trans (abs_le_scaleBar _))))

/-- Comparing departure score against threshold, using dither at arrival. -/
lemma compare (h : P.GoodDigital) (l : P.Listens) :
    Free (world P) (fun i => i.x.score < i.q.decision) := by
  have o := (observe h l).1
  have hs := cheap_zeta o
  have hd : Cheap (world P) (fun i => i.arr.score) := by
    unfold Tile.score Gr.dye Gr.width
    nc
  refine o.seen.free_compare hd (Eventually.of_forall fun i => ?_)
  rcases le_or_gt i.meeting.i 0 with hi | hi
  · exact .inl ⟨hi, i.pass.src.score.1⟩
  · exact .inr ⟨hi, i.local_properties.guard i.core, i.pass.dither⟩

/-- Optional miss translation. -/
def turn (side : Side) (r : Trial P → Prop) [DecidablePred r]
    (c : Trial P → Seat P.D.p P.D.d) (i : Trial P) : P.D.Z :=
  if r i then i.meeting.missDelta side (c i).gr.zeta else 0

lemma turn_ok (t : P.CanTurn) (side : Side)
    {r : Trial P → Prop} [DecidablePred r] (hr : Free (world P) r)
    (o : Observed (world P) meeting c)
    (hc : Tiny (world P).l (world P).L (fun i => c i - i.arr.1)) :
    Cheap (world P) (turn side r c) ∧ Tiny (world P).l a (turn side r c) := by
  obtain ⟨h, h'⟩ := t o.seen (cheap_zeta o) (guard hc) side
  refine ⟨Cheap.ite hr h .zero, h'.of_bound (Eventually.of_forall fun i => ?_)⟩
  unfold turn
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

def pastDelta : Trial P → P.D.Z :=
  turn .past (fun i => i.meeting.past) (fun i => i.arr.1)

def futureDelta : Trial P → P.D.Z :=
  turn .future (fun i => i.x.score < i.q.decision) (fun i => i.finish.1)

lemma start_eq (i : Trial P) : i.start.2 = i.arr.2 + i.pastDelta := by
  dsimp only [start, Query.input, pastDelta, turn, meeting]
  split
  · rfl
  · exact (add_zero _).symm

/-- Correct for any future miss requested. Goal: this adjusted output
should be a departure point for a through link. -/
def landing (i : Trial P) : Tile P.D := (i.finish.1, i.finish.2 - i.futureDelta)

lemma pastDelta_ok (t : P.CanTurn) (h : P.GoodDigital) (l : P.Listens) :
    Cheap (world P) pastDelta ∧ Tiny (world P).l a pastDelta := by
  have o := (observe h l).1
  have hp := o.seen.free_past
  exact turn_ok t .past (by nc) o (by simpa only [sub_self] using Tiny.zero)

lemma futureDelta_ok (t : P.CanTurn) (h : P.GoodDigital) (l : P.Listens) :
    Cheap (world P) futureDelta ∧ Tiny (world P).l a futureDelta :=
  turn_ok t .future (compare h l) (observe h l).2 (drift h)

/-! ## Codec pairing and programming -/

/-- Paired codec property, already using the actual output seat. -/
lemma paired (g : P.Linked) (h : P.GoodDigital) (l : P.Listens) :
    P.link.Paired (world P) meeting arr (fun i => i.finish.1) := by
  have p := g.process (α := Trial P) (S := world P) (q := meeting) (y := x)
    (c := fun i => i.finish.1)
  have e (i : Trial P) : i.meeting.prev = i.q := i.q.next_prev
  simp only [e] at p
  exact p (Eventually.of_forall fun _ => rfl) (Eventually.of_forall core)
    (drift h) (observe h l).1 (observe h l).2

lemma program (d : DiscreteTheorem) (g : P.Linked)
    (t : P.CanTurn) (h : P.GoodDigital) (l : P.Listens) :
    ∃ p : P.Outer → ℕ, ∀ᶠ i in (world P).l,
      i.q.x.prog = p i.q.o → i.landing ∈ P.link.track i.meeting := by
  obtain ⟨e, f, k, Y, ge, gf, s, b, eq, track⟩ := paired g h l
  -- Apply the discrete match with translations. Gives a matched virtual
  -- coordinate `z` and a program; upon specialization, `z` will be the
  -- actual output virtual coordinate.
  obtain ⟨k', Y', z, b', ek, eY, ez, p, hp⟩ := (task h).land d
    (z := fun i => i.start.2) (z' := fun i => i.finish.2)
    (Eventually.of_forall fun i => i.executed.input)
    (Eventually.of_forall fun i => i.executed.output)
    (Eventually.of_forall fun i => i.executed.destination)
    (ge.shift headroom (pastDelta_ok t h l))
    (gf.shift headroom (futureDelta_ok t h l))
    (s.shift _ _) b
    (eq.mono fun i he => by rw [start_eq, he, Codec.decode_shift])
  -- Matching implies landing on track (adjusting for future translation).
  have hit := track k' Y' b' ek eY (fun i => z i - i.futureDelta)
    (ez.congr (Eventually.of_forall fun i => by
      dsimp only; rw [Codec.decode_shift, sub_add_eq_sub_sub_swap]))

  -- Specialization guarantee.
  refine ⟨p, ?_⟩
  filter_upwards [hp, hit] with i hp hit hi
  rw [hp (i.executed.program.trans hi)] at hit
  exact hit

lemma cases_hit (i : Trial P) (h : i.landing ∈ P.link.track i.meeting) :
    (i.x.score < i.q.decision → i.meeting.unshift i.finish ∈ P.link.track i.meeting) ∧
    (i.q.decision ≤ i.x.score → i.finish ∈ P.link.track i.meeting) := by
  dsimp only [landing, futureDelta, turn] at h
  constructor
  · intro hs; rw [ite_eq_left hs] at h; exact h
  · intro hs; rw [ite_eq_right hs.not_gt, sub_zero] at h; exact h

end Trial

/-- Processing stage, including optional stops. -/
public theorem spec (compiler : Rev.CompilerTheorem) (P : Problem) (g : P.Linked)
    (t : P.CanTurn) (h : P.GoodDigital) (l : P.Listens) : P.Programmed := by
  have d : DiscreteTheorem := discrete (compile NC.Machine.exists_universal compiler)
  obtain ⟨p, hp⟩ := Trial.program d g t h l
  refine ⟨p, ?_⟩
  filter_upwards [Trial.eventually_iff.mp hp, g.local_properties, P.tendsto_next.eventually h.step]
    with q hp hg hs he x hx ha hl
  let i : Trial P := ⟨q, x, hx, hl, ha, hg, hs.executed _ ha⟩
  exact i.cases_hit (hp i rfl he)

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor
