module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges

/-!
# The cut graph

Discrete bookkeeping. Along one track there are either two or
four consecutive cells before exit, alternating interactions
and legs, with a change of vertex (and possibly epoch) for the third.
Use `Cell.Edge c i d j` to send from one cell slot to the next.
Assumptions on installed layout usually obtained via `cellNet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth

/-- Convenient graph assumptions (at one scale). -/
class CellNet [Epoch] [Cur] : Prop where
  wf : board.WF
  book_ok : book.WF board
  wired : layout.Wired

theorem cellNet [Epoch] [Designed] : Ev CellNet := by
  evt [board_wf, book_wf, design_ok.wired]
  constructor <;> assumption

theorem CellNet.noloop [Epoch] [Cur] [CellNet] : board.NoLoop :=
  CellNet.book_ok.noLoop

namespace Cell

variable {c d : Cell} {v : Vertex} {p : Port} {i j : Addr}

theorem root_eq (h : c.leg = none) : c.root = c :=
  Cell.ext rfl h.symm rfl

theorem shift_zero (c : Cell) : c.shift 0 = c :=
  Cell.ext rfl rfl (add_zero _)

theorem shift_add (c : Cell) (m n : ℤ) :
    c.shift (m + n) = (c.shift m).shift n :=
  Cell.ext rfl rfl (add_assoc ..).symm

variable [Epoch] [Cur]

/-- Grid edge. Cut slots have one track, which can change local label.
Packaged certificate (fields needn't be independent);
see `Ok.forward` and `Ok.backward`. -/
structure Edge (c : Cell) (i : Addr) (d : Cell) (j : Addr) : Prop where
  src : c.Ok
  dst : d.Ok
  slot : i ∈ c.slots
  input : j ∈ d.inputs
  alive : ¬ c.Exits
  next : c.next i = d
  nextSlot : c.nextSlot i = j
  prev : d.prev j = c
  prevSlot : d.prevSlot j = i
  epoch : c.outEp = d.ep
  port : c.port i = d.port j
  birth : c.birthEp (c.port i) = d.birthEp (d.port j)
  alternating : c.leg = none ↔ d.leg ≠ none

/-! ## Generalities -/

theorem inputs_root (c : Cell) :
    c.root.inputs = board.slotIns c.vertex := by
  rcases c with ⟨⟨_ | _, _⟩, _⟩ <;> rfl

theorem inputs_leg (h : c.leg ≠ none) :
    c.inputs = c.slots := by
  rcases c with ⟨⟨_, _ | _⟩, _⟩
  · exact False.elim (h rfl)
  · rfl

theorem inputs_sub (c : Cell) : c.inputs ⊆ c.slots := by
  by_cases h : c.leg = none
  · rw [← root_eq h, inputs_root]
    change _ ⊆ board.slots _
    rw [Board.slots_eq]
    exact Finset.subset_union_left
  rw [inputs_leg h]

theorem Has.vertex (h : c.Has p) : board.AtVertex c.vertex p := h.1

theorem Has.out (h : c.Has p) : board.HasOut p := h.vertex.out

theorem Has.leg (h : c.Has p) (hl : c.leg ≠ none) : c.leg = some p :=
  h.2.resolve_left hl

theorem Ok.leg (hc : c.Ok) (h : c.leg = some p) : c.Has p := by
  rcases c with ⟨⟨_, l⟩, _⟩
  cases h
  exact Board.AtVertex.in_leg hc

theorem Has.root (h : c.Has p) : c.root.Has p :=
  h.vertex.in_none

theorem slots_leg (h : c.leg = some p) : c.slots = {c.slot p} := by
  rw [slots, h]

theorem not_exits (h : c.leg = none) : ¬ c.Exits := by
  rw [← root_eq h]
  exact id

theorem outEp_none (h : c.leg = none) : c.outEp = c.ep := by
  rw [outEp, h]

set_option backward.isDefEq.respectTransparency.types false in
theorem outEp_shift (c : Cell) (n : ℤ) :
    (c.shift n).outEp = c.outEp + n := by
  rcases c with ⟨⟨_, _ | _⟩, _⟩
  · rfl
  simp only [outEp, shift]
  split
  · rw [add_right_comm]
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem birthEp_shift (c : Cell) (n : ℤ) (p : Port) :
    (c.shift n).birthEp p = c.birthEp p + n := by
  simp only [birthEp, shift]
  split
  · rfl
  · exact add_sub_right_comm ..

theorem slot_flight (p : Port) (ep : ℤ) : (flight p ep).slot p = p.label :=
  board.slot_birth p

theorem slots_flight (p : Port) (ep : ℤ) : (flight p ep).slots = {p.label} := by
  rw [slots_leg (p := p) rfl, slot_flight]

theorem inputs_flight (p : Port) (ep : ℤ) : (flight p ep).inputs = {p.label} :=
  slots_flight ..

theorem outEp_flight (p : Port) (ep : ℤ) :
    (flight p ep).outEp = ep + board.shift p := ite_eq_left rfl

theorem birthEp_flight (p : Port) (ep : ℤ) :
    (flight p ep).birthEp p = ep := ite_eq_left rfl

theorem flight_ok (hp : board.HasOut p) (ep : ℤ) : (flight p ep).Ok := hp.at_birth

theorem flight_of_leg (hl : c.leg = some p) (he : ¬ c.Exits) :
    c = flight p c.ep ∧ ∃ v, board.arrival p = some v := by
  rw [Exits, Board.exits, hl] at he
  have he' : c.vertex = p.birth := of_not_not (fun h => he (.inl h))
  refine ⟨Cell.ext he' hl rfl, ?_⟩
  cases ea : board.arrival p
  · exact False.elim (he (.inr ea))
  · exact ⟨_, rfl⟩

theorem outEp_short (hc : c.Ok) (h : ¬ board.Long c.toPiece) :
    c.outEp = c.ep := by
  rcases c with ⟨⟨v, _ | p⟩, _⟩
  · rfl
  simp only [outEp]
  split
  · rename_i he
    subst v
    suffices board.shift p = 0 by rw [this, add_zero]
    have hv : board.AtVertex p.birth p := hc
    unfold Board.shift
    cases hd : board.dest p
    · rfl
    · rfl
    · exact False.elim (h ⟨p, rfl, hv.out.wire hd⟩)
  · rfl

theorem Edge.ne (h : Edge c i d j) : c ≠ d := by
  rintro rfl
  exact iff_not_self h.alternating

theorem print_ok (k : Bool) (ep : ℤ) : (print k ep).Ok := trivial

theorem gate_ok {g : Gate} (hg : g ∈ layout) (ep : ℤ) : (gate g ep).Ok :=
  Layout.addr_mem hg

/-! ## Track-slot dictionary -/

section
variable [CellNet]

theorem Ok.vertex (hc : c.Ok) : board.HasVertex c.vertex :=
  Board.HasPiece.vertex hc CellNet.wf

theorem Ok.root (hc : c.Ok) : c.root.Ok := hc.vertex

theorem Has.ok (h : c.Has p) : c.Ok :=
  Board.InPiece.piece h CellNet.wf

theorem Has.port (h : c.Has p) : c.port (c.slot p) = p :=
  h.vertex.ofSlot_slot CellNet.wf

theorem Has.slot (h : c.Has p) : c.slot p ∈ c.slots := by
  by_cases hl : c.leg = none
  · rw [slots, hl]
    exact h.vertex.slot_mem CellNet.wf
  · rw [slots_leg (h.leg hl)]
    exact Finset.mem_singleton_self _

theorem Ok.slots_sub (hc : c.Ok) : c.slots ⊆ c.root.slots := by
  cases hl : c.leg with
  | none =>
    rw [root_eq hl]
  | some p =>
    rw [slots_leg hl]
    exact Finset.singleton_subset_iff.mpr (hc.leg hl).root.slot

theorem Ok.slot (hc : c.Ok) (hi : i ∈ c.slots) : c.slot (c.port i) = i :=
  (CellNet.wf.ofSlot CellNet.noloop hc.vertex (hc.slots_sub hi)).2

theorem Ok.has (hc : c.Ok) (hi : i ∈ c.slots) : c.Has (c.port i) := by
  constructor
  · exact (CellNet.wf.ofSlot CellNet.noloop hc.vertex (hc.slots_sub hi)).1
  cases hl : c.leg
  · exact .inl rfl
  · rw [slots_leg hl, Finset.mem_singleton] at hi
    rw [hi, (hc.leg hl).port]
    exact .inr rfl

theorem Has.slot_root_input (h : c.Has p) :
    c.slot p ∈ c.root.inputs ↔ c.vertex ≠ p.birth := by
  rw [inputs_root, Cell.slot]
  have hh := h.vertex
  cases hv : c.vertex with
  | print _ =>
    rw [hv] at hh
    exact iff_of_true (hh.slot_mem CellNet.wf) (by simp [Port.birth])
  | gate g =>
    rw [hv] at hh
    rcases (Board.at_gate.mp hh).2 with rfl | ⟨hw, rfl⟩
    · refine iff_of_false ?_ (fun h => h rfl)
      rw [← Port.birth, Board.slot_birth]
      intro hi
      exact CellNet.wf.separate _ ⟨hh.out.1, hi⟩ hh.out
    · apply iff_of_true
      · rw [← Port.birth, hw.slot_dst CellNet.noloop]
        exact (hw.dst CellNet.wf).2
      · intro e
        exact CellNet.noloop p hw (Vertex.gate.inj e)

theorem Has.slot_input (h : c.Has p) :
    c.slot p ∈ c.inputs ↔ c.leg ≠ none ∨ c.vertex ≠ p.birth := by
  by_cases hl : c.leg = none
  · rw [or_iff_right (not_not_intro hl), ← h.slot_root_input, root_eq hl]
  · rw [inputs_leg hl]
    exact iff_of_true h.slot (.inl hl)

theorem port_flight (hp : board.HasOut p) (ep : ℤ) :
    (flight p ep).port p.label = p :=
  hp.ofSlot CellNet.wf

theorem Ok.sail (hc : c.Ok) (hi : i ∈ c.root.slots) : (c.sail i).Ok :=
  (hc.root.has hi).vertex

theorem slots_sail (hc : c.Ok) (hi : i ∈ c.root.slots) :
    (c.sail i).slots = {i} :=
  congrArg (fun k => ({k} : Finset Addr)) (hc.root.slot hi)

/-! ## Edges -/

/-- One edge from interaction to leg for each slot. -/
theorem edge_sail (hc : c.Ok) (hi : i ∈ c.root.slots) : Edge c.root i (c.sail i) i := by
  have h : i ∈ (c.sail i).inputs := by
    rw [inputs_leg (by simp [sail]), slots_sail hc hi]
    exact Finset.mem_singleton_self _
  exact ⟨hc.root, hc.sail hi, hi, h, not_exits rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    iff_of_true rfl (by simp [sail])⟩

/-- One edge from first leg to receiving interaction if any. -/
theorem edge_flight (hp : board.HasOut p) (ha : board.arrival p = some v) (ep : ℤ) :
    Edge (flight p ep) p.label (int v (ep + board.shift p)) (board.slot v p) := by
  let d := int v (ep + board.shift p)
  have h : d.Has p := (hp.at_arrival ha).in_none
  have vne : d.vertex ≠ p.birth := by
    intro e
    change v = _ at e
    rw [e] at ha
    exact CellNet.noloop.not_arrival hp ha
  have nxt : (flight p ep).next p.label = d := by
    change int ((board.arrival p).getD _) _ = _
    rw [ha, outEp_flight]
    rfl
  have he : d.birthEp p = ep := by
    rw [birthEp, ite_eq_right vne]
    exact add_sub_cancel_right ..
  change Edge _ _ d (d.slot p)
  exact {
    src := flight_ok hp ep
    dst := h.ok
    slot := by rw [slots_flight]; exact Finset.mem_singleton_self _
    input := h.slot_root_input.mpr vne
    alive := by
      rintro (e | e)
      · exact e rfl
      · rw [ha] at e; contradiction
    next := nxt
    nextSlot := congrArg (fun d => d.slot p) nxt
    prev := by
      change flight (d.port _) _ = _
      rw [h.port, he]
    prevSlot := congrArg Port.label h.port
    epoch := outEp_flight ..
    port := by rw [port_flight hp, h.port]
    birth := by rw [port_flight hp, h.port, he, birthEp_flight]
    alternating := by simp [flight, d, int] }

/-- Non-exit, via any output slot: get edge to next cell. -/
theorem Ok.forward (hc : c.Ok) (he : ¬ c.Exits) (hi : i ∈ c.slots) :
    Edge c i (c.next i) (c.nextSlot i) := by
  cases hl : c.leg with
  | none =>
    rw [← root_eq hl]
    exact edge_sail hc (hc.slots_sub hi)
  | some p =>
    obtain ⟨e, v, ha⟩ := flight_of_leg hl he
    rw [e, slots_flight, Finset.mem_singleton] at hi
    rw [e, hi]
    have h := edge_flight (hc.leg hl).out ha c.ep
    rwa [h.next, h.nextSlot]

/-- Via any input slot: get edge from previous cell. -/
theorem Ok.backward (hc : c.Ok) (hi : i ∈ c.inputs) :
    Edge (c.prev i) (c.prevSlot i) c i := by
  have hs := c.inputs_sub hi
  by_cases hl : c.leg = none
  · let p := c.port i
    have hp : c.Has p := hc.has hs
    have ei : c.slot p = i := hc.slot hs
    rw [← ei] at hi
    have ne := (hp.slot_input.mp hi).resolve_left (not_not_intro hl)
    have h := edge_flight hp.out (hp.vertex.2.resolve_left ne) (c.ep - board.shift p)
    rw [sub_add_cancel] at h
    change Edge _ _ c.root (c.slot p) at h
    rw [root_eq hl, ei] at h
    rwa [h.prev, h.prevSlot]
  · have h := edge_sail hc (hc.slots_sub hs)
    rw [show c.sail i = c from Cell.ext rfl ((hc.has hs).leg hl).symm rfl] at h
    rwa [h.prev, h.prevSlot]

/-! ## Gate lookups -/

variable {g : Gate}

theorem slots_gate (hg : g ∈ layout) (ep : ℤ) : (gate g ep).slots = g.ports := by
  change (layout.board.node g.addr).ins ∪ (layout.board.node g.addr).outs = _
  rw [CellNet.wired.node_eq hg]
  rfl

theorem inputs_gate (hg : g ∈ layout) (ep : ℤ) : (gate g ep).inputs = g.ins :=
  congrArg (fun n => n.ins) (CellNet.wired.node_eq hg)

theorem zone_gate (hg : g ∈ layout) (ep : ℤ) : (gate g ep).zone = g.zone :=
  congrArg Gate.zone (CellNet.wired.get_addr hg)

theorem port_gate_in (hg : g ∈ layout) (hi : i ∈ g.ins) (ep : ℤ) :
    (gate g ep).port i = board.src (g.port i) :=
  ((CellNet.wired.hasIn hg).mpr hi).ofSlot CellNet.wf CellNet.noloop

theorem port_gate_out (hg : g ∈ layout) (hi : i ∈ g.outs) (ep : ℤ) :
    (gate g ep).port i = g.port i :=
  ((CellNet.wired.hasOut hg).mpr hi).ofSlot CellNet.wf

theorem sail_gate_out (hg : g ∈ layout) (hi : i ∈ g.outs) (ep : ℤ) :
    (gate g ep).sail i = flight (g.port i) ep := by
  rw [sail, port_gate_out hg hi]
  rfl

theorem edge_gate_out (hg : g ∈ layout) (hi : i ∈ g.outs) (ep : ℤ) :
    Edge (gate g ep) i (flight (g.port i) ep) i := by
  rw [← sail_gate_out hg hi]
  apply edge_sail (gate_ok hg ep)
  show i ∈ (gate g ep).slots
  rw [slots_gate hg]
  exact Finset.mem_union_right _ hi

theorem outEp_gate_out (hg : g ∈ layout) (i : Addr) (ep : ℤ) :
    (flight (g.port i) ep).outEp = ep + g.shift i :=
  (outEp_flight ..).trans (congrArg (ep + ·) (CellNet.wired.shift hg))

end
end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
