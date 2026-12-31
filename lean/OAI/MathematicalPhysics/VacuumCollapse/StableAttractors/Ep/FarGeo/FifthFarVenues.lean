module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarSpots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI

/-! # Cell venues and time partitions

See Far.1 and Beam.2. Continuing from the incidence geometry in
`Spots`, we prove scene bounds and coverage.

* `Ticket c p x`: membership in doubled cell aperture. Implies Stage
  via the time partition and contact geometry. Overlap of cells.
* `duct_bounds`, `bounds`: intrinsic geometry of the apertures,
  gate visits, epochs, outflow, etc. (see also `SetUp`).
* `cover`: where a nonzero charge is allowed (in the work region),
  there is some cell whose *narrowed* aperture already covers the point.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo

set_option autoImplicit false

open scoped Dominance EvRW Price VDom

open Kit Far Filter Topology
open scoped Accelerate EstAuto

open Cell (cut_mag clear_mag int_ends)

/-! ## Time partition along each track

`Schedule` expresses, internally, placement of interaction centers
separated from stop and (if secondary) birth, by enough margin for
the cuts. We derive an actual partition: cell intervals along any
one duct, ranked 0..3, form a chain from birth-minus-cutWidth to
stop, with `forward` and `backward` following cell graph edges. -/

section

def rank (c : Cell) (p : Port) : ℕ :=
  (if c.leg = none then 0 else 1) + (if c.vertex = p.birth then 0 else 2)

lemma rank_le (c : Cell) (p : Port) : rank c p ≤ 3 := by unfold rank; split_ifs <;> decide

variable [Epoch] [Cur]

class Schedule : Prop extends CellNet where
  atBirth {c : Cell} {p : Port} : c.Has p → c.vertex = p.birth →
    c.center = (c.tube p).birth
  later {c : Cell} {p : Port} : c.Has p → c.vertex ≠ p.birth →
    (c.tube p).birth + 4 * cutWidth ≤ c.center
  before {c : Cell} {p : Port} : c.Has p → c.center + 4 * cutWidth ≤ (c.tube p).stop

namespace Schedule
variable {c d : Cell} {p : Port}

lemma same (hc : c.Has p) (hd : d.Has p) (b : c.birthEp p = d.birthEp p)
    (e : rank c p = rank d p) : c = d := by
  have r : (c.leg = none ↔ d.leg = none) ∧ (c.vertex = p.birth ↔ d.vertex = p.birth) := by
    unfold rank at e
    grind only
  have v : c.vertex = d.vertex := by
    have := hc.vertex.2
    have := hd.vertex.2
    grind only
  ext
  · exact v
  · have := hc.2
    have := hd.2
    grind only
  · simp only [Cell.birthEp, v] at b
    split at b <;> omega

lemma hi_exit (h : c.Has p) (e : c.Exits) : c.hi = (c.tube p).stop := by
  have := h.leg (fun he => Cell.not_exits he e)
  simp [Cell.hi, this, e]

/-- Duct version of `Cell.Edge`. -/
structure Next (c d : Cell) (p : Port) : Prop extends Cell.Edge c (c.slot p) d (d.slot p) where
  left : c.Has p
  right : d.Has p

variable [Schedule]

lemma toNext {i j : Addr} (e : Cell.Edge c i d j) (hp : c.port i = p) : Next c d p := by
  subst p
  have h := d.inputs_sub e.input
  refine ⟨?_, e.src.has e.slot, e.port.symm ▸ e.dst.has h⟩
  rw [e.src.slot e.slot, e.port, e.dst.slot h]
  exact e

lemma Next.start (e : Next c d p) : c.birthEp p = d.birthEp p := by
  simpa only [e.left.port, e.right.port] using e.birth

lemma Next.same_tube (e : Next c d p) : c.tube p = d.tube p := by
  unfold Cell.tube; rw [e.start]

lemma forward (hc : c.Has p) (he : ¬ c.Exits) : ∃ d, Next c d p :=
  ⟨_, toNext (hc.ok.forward he hc.slot) hc.port⟩

lemma backward (hd : d.Has p) (i : d.slot p ∈ d.inputs) : ∃ c, Next c d p := by
  have h := hd.ok.backward i
  exact ⟨_, toNext h (h.port.trans hd.port)⟩

lemma Next.link (e : Next c d p) :
    rank c p + 1 = rank d p ∧ c.lo + 2 * cutWidth ≤ c.hi := by
  by_cases h : c.leg = none
  · have v : c.vertex = d.vertex := by rw [← e.next, Cell.next, h]; rfl
    constructor
    · simp only [rank, h, e.alternating.mp h, v, ite_true, ite_false]; omega
    · price only [int_ends h]
  · have dr : d.leg = none := not_not.mp (mt e.alternating.mpr h)
    have cv : c.vertex = p.birth := by
      rw [(Cell.flight_of_leg (e.left.leg h) e.alive).1]; rfl
    have dv := (e.right.slot_input.mp e.input).resolve_left (not_not_intro dr)
    constructor
    · simp [rank, h, cv, dr, dv]
    · have t := later e.right dv
      rw [← e.same_tube, ← atBirth e.left cv] at t
      price only [e.hi, c.lo_bounds.1, t, d.lo_bounds.2]

lemma span (h : c.Ok) : c.lo + 2 * cutWidth ≤ c.hi := by
  cases e : c.leg with
  | none => price only [int_ends e]
  | some p =>
    have hp := h.leg e
    by_cases he : c.Exits
    · rw [hi_exit hp he]
      price [Cell.cut_pos, c.lo_bounds.1, before hp]
    · obtain ⟨_, n⟩ := forward hp he
      exact n.link.2

lemma born (h : c.Has p) : (c.tube p).birth ≤ c.lo + cutWidth := by
  by_cases e : c.vertex = p.birth
  · price [atBirth h e, c.lo_bounds.2]
  · price [later h e, c.lo_bounds.2, Cell.cut_pos]

lemma after (h : c.Has p) (i : c.slot p ∈ c.inputs) : (c.tube p).birth ≤ c.lo - cutWidth := by
  obtain ⟨d, n⟩ := backward h i
  rw [← n.same_tube]
  price only [born n.left, n.hi, n.link.2]

lemma stop (h : c.Has p) : c.hi ≤ (c.tube p).stop := by
  by_cases e : c.Exits
  · exact (hi_exit h e).le
  obtain ⟨d, n⟩ := forward h e
  rw [n.same_tube, n.hi]
  price [before n.right, d.lo_bounds.1, Cell.cut_pos]

lemma order (hc : c.Has p) (hd : d.Has p) (b : c.birthEp p = d.birthEp p)
    (h : rank c p < rank d p) :
    c.hi ≤ d.lo ∧ (Next c d p ∨ c.hi + 2 * cutWidth ≤ d.lo) := by
  induction nr : rank d p generalizing d with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, f⟩ := backward hd (hd.slot_input.mpr (by unfold rank at nr; grind only))
    obtain ⟨r, t⟩ := f.link
    rw [← f.hi]
    have k := b.trans f.start.symm
    by_cases s : rank c p = rank a p
    · rw [same hc f.left k s]; exact ⟨le_rfl, .inl f⟩
    · have := (ih f.left k (by omega) (by omega)).1
      exact ⟨by price only [Cell.cut_pos, this, t], .inr (by price only [this, t])⟩

lemma central (h : c.Has p) {t : ℝ} (ht : c.During 2 t) {v : Vertex} {j : ℤ}
    (hv : Visits p (c.birthEp p) v j) (g : |t - vertexTime v j| < cutWidth / 2) : c.leg = none := by
  let d := Cell.int v j
  have hd : d.Has p := ⟨hv.1, .inl rfl⟩
  have b : c.birthEp p = d.birthEp p := hv.2.symm
  change |t - d.center| < _ at g
  have ends := int_ends (c := d) rfl
  rcases lt_trichotomy (rank c p) (rank d p) with r | r | r
  · price only [ends, g, ht.2, (order h hd b r).1]
  · rw [same h hd b r]; rfl
  · price only [ends, g, ht.1, (order hd h b.symm r).1]

lemma partition (p : Port) (i : ℤ) (hp : board.HasOut p) {t : ℝ}
    (l : (duct p i).birth - cutWidth ≤ t) (r : t ≤ (duct p i).stop) :
    ∃ c : Cell, c.Has p ∧ c.birthEp p = i ∧ c.lo ≤ t ∧ t ≤ c.hi := by
  let d := Cell.int p.birth i
  have h : d.Has p := ⟨⟨hp, .inl rfl⟩, .inl rfl⟩
  have b : d.birthEp p = i := by simp [d, Cell.int, Cell.birthEp]
  have g : d.lo ≤ t := by
    rw [(int_ends (c := d) rfl).1, atBirth h rfl]
    rwa [Cell.tube, b]
  -- Advance along the chain as long as the interval falls short.
  clear_value d
  induction n : 4 - rank d p generalizing d with
  | zero => have := rank_le d p; omega
  | succ _ ih =>
    by_cases e : t ≤ d.hi
    · exact ⟨d, h, b, g, e⟩
    have live : ¬ d.Exits := by intro hd; apply e; rwa [hi_exit h hd, Cell.tube, b]
    obtain ⟨c, m⟩ := forward h live
    apply ih _ m.right (m.start.symm.trans b) (by price only [m.hi, e])
    have := m.link.1; omega

end Schedule
end

/-! ## Tickets
Tickets imply strip and stage: in an interaction cell one is
near the vertex at the cut scale; in a leg there can be no seam
scale vertex contact by partition (`central`). This also
identifies the overlap pattern: overlaps must use the same
track, in adjacent cells. -/

/-- Geometric inputs for venues and scene optics on the installed ducts. -/
class SetUp [Epoch] : Prop extends Incidence, GateInterfaces, GatePatches,
    DuctRegions, DuctOutflow where
  inks : Ink

attribute [instance] SetUp.inks

variable [Epoch] {c : ℋ Cell} {p q : ℋ Port} {v : ℋ Vertex} {i j : ℋ ℤ}
    {x : ℋ (X 4)} {b b' : ℝ} {t : ℋ ℝ}
    {g : ℋ Addr} {late : ℋ Bool}

lemma enlarge (le : b ≤ b') (hx : Ev (x ∈ work b)) : Ev (x ∈ work b') :=
  hx.mono fun h => mono_work le h

lemma seam_pos : Ev (0 < clearWidth) := .all Cell.clear_pos

structure Ticket (c : ℋ Cell) (p : ℋ Port) (x : ℋ (X 4)) : Prop where
  has : Ev (c.Has p)
  ap : Ev (c.Aperture p 2 x)

lemma ticket (h : Ev (c.Has p)) (hx : Cell.Near c p x) : Ticket c p x :=
  ⟨h, hx.aperture (by norm_num)⟩

lemma seated (h : (Cell.view c).has x) : ∃ p : ℋ Port, Ticket c p x := by
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, ticket hp hx⟩

namespace Ticket
variable (u : Ticket c p x)
include u

lemma time : Ev (c.During 2 ((c.tube p).time x)) := by evt [u.ap] with h; exact h.2.2

lemma labels : K.Bd (-0.9994 * a) ((c.tube p).labels x) := by
  have e : Ev (‖(c.tube p).labels x‖ ≤ 2 * clearWidth) := by evt [u.ap] with h; exact h.2.1
  dominance only [e, clear_mag]

end Ticket

variable [SetUp]

lemma schedule : Ev Schedule := by
  have atB : Ev (∀ (c : Cell) p, c.Has p →
       (c.vertex = p.birth → c.center = (c.tube p).birth) ∧
       (c.vertex ≠ p.birth → (c.tube p).birth + 4 * cutWidth ≤ c.center) ∧
       c.center + 4 * cutWidth ≤ (c.tube p).stop) := by
    rw [Ev.forall_iff]; intro c
    rw [Ev.forall_iff]; intro p
    rw [Ev.imp_iff, Ev.and_iff, Ev.and_iff, Ev.imp_iff, Ev.imp_iff]
    intro h
    have s := Routing.visit (visit_slot h)
    unfold Cell.center Cell.tube
    refine ⟨(Ev.imp_iff.mp s.birth), fun e => ?_, ?_⟩
    · vdom [s.second e, cut_mag, a_pos]
    · vdom [s.stop, s.buffer, cut_mag, a_pos]
  evt [cellNet, atB] with n a
  exact ⟨fun h => (a _ _ h).1, fun h => (a _ _ h).2.1, fun h => (a _ _ h).2.2⟩

lemma ok_slot (h : Ev (c.Has p)) : Ev c.Ok := by evt [cellNet, h]; exact h.ok

lemma here_when (hp : Ev (c.Has p)) {t : ℋ ℝ} {y : ℋ (X 3)}
    (ht : Ev (c.During 8 t)) (hy : K.Bd (-0.998 * a) y) :
    Duct.Here (c.tube p) (X.cons t y) := by
  have e : Ev ((c.tube p).birth ≤ c.lo + cutWidth ∧ c.hi ≤ (c.tube p).stop) := by
    evt [schedule, hp]; exact ⟨Schedule.born hp, Schedule.stop hp⟩
  have r : K.Lo (-0.985 * a) (c.tube p).radius := rad _ (has_out hp)
  constructor
  · change K.g.Dom ((c.tube p).over t) _
    unfold Duct.over
    unfold Cell.During at ht
    vdom [e, ht, r, cut_mag, a_pos]
  · simp only [X.tail_cons]
    vdom [r, hy, a_pos]

namespace Ticket
variable (u : Ticket c p x)
include u

lemma ok : Ev c.Ok := ok_slot u.has

lemma inside : Duct.Inside (c.tube p) x := by
  have s : Ev (c.During 8 ((c.tube p).time x)) :=
    u.time.mono fun h => h.mono (by norm_num)
  have g := here_when u.has s (u.labels.mono widths)
  simp only [Duct.time, Duct.labels, X.cons_tail] at g
  exact ⟨g, by evt [u.ap] with h; exact h.1⟩

lemma strip : Strip (-0.9994 * a) p (c.birthEp p) x :=
  ⟨has_out u.has, u.inside, u.labels⟩

lemma spot (h : Ev (c.leg = none)) : Spot (-0.998 * a) c.vertex c.ep x := by
  have g : Ev (c.lo = c.center - cutWidth ∧ c.hi = c.center + cutWidth) :=
    h.mono fun h => int_ends h
  have t : K.Bd (-0.998 * a) ((c.tube p).time x - c.center) := by
    have t := u.time; unfold Cell.During at t
    vdom [t, g, cut_mag]
  unfold Cell.tube Cell.center at t
  have back := split_back.mpr ⟨t, u.strip.labels.mono widths⟩
  have v := Routing.visit (visit_slot u.has)
  have l := (GoodDucts.good _ u.strip.valid).clear.lip v.here u.strip.inside.here
  exact ⟨has_vertex u.ok, by vdom [v.center, l, back, u.strip.inside.eq, a_pos]⟩

lemma stage : Stage c x where
  ok := u.ok
  int := u.spot
  leg {q} hl := by
    have e : Ev (q = p) := by
      evt [u.has, hl] with h hl
      exact Option.some.inj (hl.symm.trans (h.leg (by simp [hl])))
    evrw [e]
    exact u.strip
  lone h v j g := by
    have k := g.through widths u.strip
    have d := (g.walk k widths widths).2
    have t : Ev (|(duct p (c.birthEp p)).time x - vertexTime v j| < cutWidth / 2) := by
      vdom [d, cut_mag, cut_pos, a_pos]
    apply Ev.const_iff.mp
    evt [schedule, u.has, h, k, t, u.time] with ss hp h k t ht
    exact h (Schedule.central hp ht k t)

lemma overlap {d : ℋ Cell} (z : Ticket d q x) (ne : Ev (c ≠ d)) :
    Ev (p = q ∧ ((¬ c.Exits ∧ c.next (c.slot p) = d) ∨ (¬ d.Exits ∧ d.next (d.slot q) = c))) := by
  rcases evsplit ((p, c.birthEp p) = (q, d.birthEp q)) with e | e
  · evt [schedule, u.has, z.has, u.time, z.time, ne, e] with ss hp hq ht hu ne e
    obtain ⟨w, b⟩ := Prod.mk.inj e
    rw [← w] at b hq hu ⊢
    unfold Cell.tube at ht hu
    rw [← b] at hu
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy (rank c p) (rank d p) with r | r | r
    · rcases (Schedule.order hp hq b r).2 with h | h
      · exact .inl ⟨h.alive, h.next⟩
      · price only [h, ht.2, hu.1, Cell.cut_pos]
    · exact (ne (Schedule.same hp hq b r)).elim
    · rcases (Schedule.order hq hp b.symm r).2 with h | h
      · exact .inr ⟨h.alive, h.next⟩
      · price only [h, hu.2, ht.1, Cell.cut_pos]
  · obtain ⟨_, _, sp, -⟩ := u.strip.contact z.strip widths widths e
    obtain ⟨a, b, h⟩ := u.stage.of_spot sp
    obtain ⟨a', b', h'⟩ := z.stage.of_spot sp
    evt [ne, a, b, h, a', b', h']
    exact (ne (Cell.ext (b.symm.trans b') (a.trans a'.symm) (h.symm.trans h'))).elim

lemma stop (hq : Ev (c.Has q)) :
    Ev ((c.tube q).time x ≤ (c.tube q).stop + cutWidth) := by
  rcases evsplit (c.leg = none) with h | h
  · have v := visit_slot hq
    have t := ((u.spot h).walk v widths widths).2
    unfold Cell.tube
    vdom [t, (Routing.visit v).stop, (Routing.visit v).buffer, cut_pos, a_pos]
  · evt [schedule, h, hq, u.has, u.time] with ss h hq hp ht
    rw [Option.some.inj ((hq.leg h).symm.trans (hp.leg h))]
    price only [ht.2, Schedule.stop hp, Cell.cut_pos]

lemma foot (hq : Ev (c.Has q)) (l : K.Bd (-a) ((c.tube q).labels x))
    (b : K.Bd (-a) (max 0 ((c.tube q).birth - (c.tube q).time x))) :
    Foot (-a) q (c.birthEp q) x := by
  have s := u.stage.strip hq
  have e := u.stop hq
  unfold Cell.tube at e
  exact ⟨⟨s.valid, s.inside, l⟩, b, by vdom [e]⟩

end Ticket

/-! ## Scene bounds
* In work, width footprint implies aperture (before exit).
* Conversely, in non-exit cells even aperture implies work.
* Around gates and the print: common clock at interaction.
* Epoch control of endpoints.
-/

lemma Foot.early (h : Foot b p i x) (hb : b < 0) (hx : Ev (x ∈ work 49)) :
    Ev ((duct p i).time x < (duct p i).stop) ∧ K.Lo 0 ((duct p i).stop - (duct p i).time x) := by
  have g : K.Lo 0 (x 0 - (duct p i).stop) := by
    by_contra e
    apply Ev.not_iff.mp ((DuctRegions.geo i h.valid).rim h.inside e) hx
  constructor <;> vdom [g, (clear i h.valid).clock h.inside, h.stop, hb, cut_mag, a_pos]

lemma Foot.cover (h : Foot (-a) p i x) (hx : Ev (x ∈ work 30)) :
    ∃ c : ℋ Cell, Ev c.Ok ∧ Ev (c.Has p) ∧ Ev (c.Aperture p 0.1 x) := by
  have r := h.early widths (enlarge (by norm_num) hx)
  have l : Ev ((duct p i).birth - cutWidth ≤ (duct p i).time x) := by
    vdom [h.birth, cut_mag, cut_pos, a_pos]
  have w : Ev (Cell.Wide 0.1 ((duct p i).labels x)) := by
    unfold Cell.Wide; vdom [seam_pos, clear_mag, h.labels, a_pos]
  have e : Ev (∃ c : Cell, c.Ok ∧ c.Has p ∧ c.Aperture p 0.1 x) := by
    evt [schedule, h.valid, l, r.1, w, h.inside.eq] with s g l r w eqn
    obtain ⟨c, hc, b, a, t⟩ := Schedule.partition p i g l r.le
    refine ⟨c, hc.ok, hc, ?_⟩
    unfold Cell.Aperture Cell.tube; rw [b]
    exact ⟨eqn, w, by unfold Cell.During; price only [a, t, Cell.cut_pos]⟩
  simpa only [Ev.exists_iff, Ev.and_iff] using e

lemma early (hp : Ev (c.Has p)) (hx : Duct.Inside (c.tube p) x)
    (ht : Ev ((c.tube p).time x ≤ c.lo + cutWidth)) : Ev (x ∈ work 20) := by
  refine (Routing.visit (visit_slot hp)).early hx ?_
  change ¬ K.Lo 0 (max ((c.tube p).time x - c.center) 0)
  have g : Ev (c.lo ≤ c.center + cutWidth) := .all c.lo_bounds.1
  vdom [ht, g, cut_mag, a_pos]

lemma next_ticket (hp : Ev (c.Has p)) (he : Ev (¬ c.Exits)) :
    ∃ d : ℋ Cell, Ev (d.Has p) ∧ Ev (c.tube p = d.tube p) ∧ Ev (c.hi = d.lo) ∧
      Ev (c.outEp = d.ep) := by
  refine ⟨c.next (c.slot p), ?_⟩
  simp only [← Ev.and_iff]
  evt [schedule, hp, he]
  obtain ⟨d, e⟩ := Schedule.forward hp he
  rw [e.next]
  exact ⟨e.right, e.same_tube, e.hi, e.epoch⟩

lemma Ticket.core (u : Ticket c p x) (e : Ev (¬ c.Exits ∨ (c.tube p).time x ≤ c.lo + cutWidth)) :
    Ev (x ∈ work 20) := by
  rcases Ev.or_iff.mp e with g | g
  · obtain ⟨d, h, t, l, -⟩ := next_ticket u.has g
    apply early h
    · evrw [← t]; exact u.inside
    · evrw [← t, ← l]
      evt [u.time, cut_pos] with a z
      price [a.2]
  · exact early u.has u.inside g

lemma Ticket.outflow (u : Ticket c p x) (hx : Ev (x ∈ work 20))
    (ht : Ev (t ∈ Set.uIcc c.lo ((c.tube p).time x))) :
    Ev ((c.tube p).emb (X.cons t ((c.tube p).labels x)) ∈ work 20) := by
  have g : Ev (c.During 8 t) := by
    evt [schedule, u.ok, u.time, ht] with n ok a h
    unfold Cell.During at a ⊢
    price only [Set.mem_uIcc.mp h, Schedule.span ok, Cell.cut_pos, a]
  have q := here_when u.has g (u.labels.mono widths)
  rcases evsplit (t ≤ (c.tube p).time x) with e | e
  · have hu : Ev ((c.tube p).emb ((c.tube p).back x) ∈ work 20) := by
      evrw [u.inside.eq]; exact hx
    exact DuctOutflow.earlier (has_out u.has) q u.inside.here
      (by evt []; rw [X.tail_cons]; rfl) e hu
  · have k : Duct.Clear (c.tube p) (ER.tensor g0) z z := clear _ (has_out u.has)
    refine early u.has (k.inside q) ?_
    evt [e, ht, cut_pos, (k.sound q).back_eq] with e h cp b
    unfold Duct.time; rw [b]; change t ≤ _
    price only [Set.mem_uIcc.mp h, cp, e]

lemma Spot.print (h : Spot (-0.996 * a) (.print late) j x) :
    H.Bd (-0.8) (x - fromPrint late j 0) := by
  have e : Ev (event (.print late) j = fromPrint late j 0) := by
    evt [Photo.data] with p
    rw [event_print, ← p.from_shift, zero_add]
  evrw [← e]
  dominance only [h.dist]

omit [SetUp] in
lemma Spot.gate (h : Spot (-0.996 * a) (.gate g) j x) :
    H.Bd (-0.996) (x - (sillAt g j).x) := by
  simp only [← event_gate]
  dominance only [h.dist]

lemma Spot.gated (h : Spot (-0.996 * a) (.gate g) j x)
    (hp : Ev (Visits p i (.gate g) j)) :
    Ev ((duct p i).time =ᶠ[𝓝 x] vertexClock (.gate g) j) ∧
    Duct.Sound (duct p i) (ER.tensor g0) ((duct p i).back x) (0.99 * a) (0.99 * a) := by
  obtain ⟨f, t⟩ := h.walk hp widths widths
  simp only [vertexTime_eq, event_gate] at t
  have u : H.Bd (-0.3) ((duct p i).time x - (sillAt g j).x 0) := by dominance only [t]
  obtain ⟨c, s⟩ := (visit_gated hp).near f.inside.here u
  simp only [vertexClock_gate]
  evrw [f.inside.eq] at c
  exact ⟨c, s⟩

lemma Spot.clock (h : Spot (-0.996 * a) v j x) (hp : Ev (Visits p i v j)) :
    Ev ((duct p i).time =ᶠ[𝓝 x] vertexClock v j) := by
  revert h hp
  rcases split_vertex v with ⟨g, e⟩ | ⟨l, e⟩ <;> evrw [e] <;> intro h hp
  · exact (h.gated hp).1
  · obtain ⟨pr, b⟩ := visit_print hp
    evrw [← b]
    simp only [vertexClock_print]
    exact ((Landings.good j pr).aperture h.print).2

lemma center_epoch (ok : Ev c.Ok) : ordinary.Dom (c.center - mark c.ep) 1 :=
  (Routing.vertex _ _ (has_vertex ok)).2

lemma lo_epoch (ok : Ev c.Ok) : ordinary.Dom (c.lo - mark c.ep) 1 := by
  have g : Ev (c.lo ≤ c.center + cutWidth ∧ c.center - cutWidth ≤ c.lo) :=
    .all c.lo_bounds
  vdom [g, cut_mag, center_epoch ok, a_pos]

lemma hi_epoch (ok : Ev c.Ok) : ordinary.Dom (c.hi - mark c.outEp) 1 := by
  rcases leg_choice c with h | ⟨p, h⟩
  · have t : Ev (c.outEp = c.ep) := by evt [h]; exact Cell.outEp_none h
    evrw [t]
    have g : Ev (c.hi = c.center + cutWidth) := h.mono fun h => (int_ends h).2
    vdom [g, cut_mag, center_epoch ok, a_pos]
  have hp := has_leg ok h
  rcases evsplit c.Exits with e | e
  · have i : Ev (c.outEp = c.birthEp p + board.shift p) := by
      evt [h]
      simp only [Cell.outEp, h, Cell.birthEp]
      split <;> omega
    have t : Ev (c.hi = (c.tube p).stop) := by evt [hp, e]; exact Schedule.hi_exit hp e
    evrw [i, t]
    exact (DuctRegions.geo _ (has_out hp)).stop
  obtain ⟨d, q, _, t, i⟩ := next_ticket hp e
  evrw [i, t]
  exact lo_epoch (ok_slot q)

lemma duct_bounds (hp : Ev (c.Has p)) : Cell.DuctBounds c p where
  radius := (rad _ (has_out hp)).mono widths
  clear := clear _ (has_out hp)
  here := here_when hp
  born := by evt [schedule, hp]; exact Schedule.born hp
  birth_new h := by evt [schedule, hp, h]; exact (Schedule.atBirth hp h.2).symm
  after h := by evt [schedule, hp, h]; exact Schedule.after hp h
  loc gl h := (Ticket.spot ⟨hp, h⟩ gl).dist
  contact {x} _ {b} hb hd h := by
    have s : Spot b c.vertex c.ep x := ⟨has_vertex (ok_slot hp), h⟩
    obtain ⟨f, t⟩ := s.walk (visit_slot hp) hb (hd.trans widths)
    exact ⟨f.inside, t, f.labels⟩
  clock {x} _ h := by
    have s : Spot (-0.996 * a) c.vertex c.ep x :=
      ⟨has_vertex (ok_slot hp), h.mono widths⟩
    exact (s.clock (visit_slot hp)).mono (fun h => h.eq_of_nhds)
  work_full h :=
    enlarge (by norm_num) ((DuctRegions.geo _ (has_out hp)).work (Ticket.inside ⟨hp, h⟩))
  work_core h := Ticket.core ⟨hp, h⟩
  outflow h := by intros; exact Ticket.outflow ⟨hp, h⟩ ‹_› ‹_›

lemma bounds (ok : Ev c.Ok) : Cell.SceneBounds c where
  interval := by evt [schedule, ok]; exact Schedule.span ok
  lo_epoch := K.mag_exp_zero (lo_epoch ok)
  hi_epoch := K.mag_exp_zero (hi_epoch ok)
  tube := duct_bounds
  proximity {x} gl h {p q} hp hq ne {b} hb hl hr := by
    by_cases n : b < 0
    · exact (Strip.sharp ⟨has_out hp, ((duct_bounds hp).contact gl widths le_rfl h).1, hl⟩
        ⟨has_out hq, ((duct_bounds hq).contact gl widths le_rfl h).1, hr⟩ hb n ne
        ⟨has_vertex ok, h⟩ widths).dist
    · exact h.mono (by price only [n, a_pos])

/-! ## Coverage -/

lemma cover (hx : Ev (x ∈ work 30)) (h : beamActive x) :
    ∃ (c : ℋ Cell) (p : ℋ Port), Ev c.Ok ∧ Ev (c.Has p) ∧ Ev (c.Aperture p 0.1 x) := by
  obtain ⟨r, ne, a⟩ := h
  obtain ⟨c, s⟩ := (live a).stage ne
  have ex : Ev (∃ k, k ∈ (word c r).support) := by
    evt [ne, (live a).valid] with ne v
    apply Finset.nonempty_iff_ne_empty.mpr
    intro e; apply ne
    exact v.length_zero (by
      rw [← r.mass_word board c.vertex]; exact mass_eq_zero.mpr (Finsupp.support_eq_empty.mp e))
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp ex
  obtain ⟨_, hc, hp, g⟩ := ((s.enabled a).foot hk).cover hx
  exact ⟨_, _, hc, hp, g⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo
