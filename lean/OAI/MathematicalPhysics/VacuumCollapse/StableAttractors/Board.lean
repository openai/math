module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPieces
public import Mathlib.Data.Finset.Union

/-!
# Elementary graph lemmas

On a WF NoLoop board the `track` and `localPort` conversions are inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board

set_option autoImplicit false

variable {b : Board} {p q : Port} {g : Addr} {v : Vertex} {i : Bool} {s : ℤ} {k : Piece}

theorem HasOut.port (h : b.HasOut p) : b.HasPort p := .inr h

theorem HasIn.port (h : b.HasIn p) : b.HasPort p := .inl h

theorem HasPort.gate (h : b.HasPort p) : p.gate ∈ b.gates :=
  h.elim And.left And.left

theorem Prints.printing (h : b.Prints p i) : b.Printing p := ⟨_, h⟩

theorem Printing.out (h : b.Printing p) : b.HasOut p :=
  h.elim fun _ h => h.1

theorem dst_of_link (h : b.dest p = .link q s) : b.dst p = q := by
  unfold dst; rw [h]

theorem shift_of_link (h : b.dest p = .link q s) : b.shift p = s := by
  unfold shift; rw [h]

theorem shift_of_print (h : b.dest p = .print i) : b.shift p = 0 := by
  unfold shift; rw [h]

theorem shift_of_free (h : b.dest p = .free) : b.shift p = 0 := by
  unfold shift; rw [h]

theorem HasOut.wire (h : b.HasOut p) (e : b.dest p = .link q s) : b.IsWire p := by
  refine ⟨h, ?_⟩
  rw [dst_of_link e, shift_of_link e, e]

theorem IsWire.out (h : b.IsWire p) : b.HasOut p := h.1

theorem HasIn.regular (h : b.HasIn p) (w : b.WF) : b.Regular p :=
  ⟨h.port, fun e => w.separate _ h e.out⟩

theorem IsWire.regular (h : b.IsWire p) : b.Regular p :=
  ⟨h.out.port, fun ⟨_, hp⟩ => by cases hp.2.symm.trans h.2⟩

theorem IsWire.dst (h : b.IsWire p) (w : b.WF) : b.HasIn (b.dst p) := w.target _ h

theorem HasIn.src (h : b.HasIn p) (w : b.WF) : b.IsWire (b.src p) := (w.src_spec h).1

theorem HasIn.dst_src (h : b.HasIn p) (w : b.WF) : b.dst (b.src p) = p := (w.src_spec h).2

theorem IsWire.src_dst (h : b.IsWire p) (w : b.WF) : b.src (b.dst p) = p :=
  w.inj _ _ ((h.dst w).src w) h ((h.dst w).dst_src w)

/-! ## Vertices -/

theorem HasOut.at_birth (h : b.HasOut p) : b.AtVertex p.birth p :=
  ⟨h, .inl rfl⟩

theorem IsWire.arrival (h : b.IsWire p) : b.arrival p = some (.gate (b.dst p).gate) := by
  unfold Board.arrival
  rw [h.2]

theorem IsWire.at_dst (h : b.IsWire p) : b.AtVertex (.gate (b.dst p).gate) p :=
  ⟨h.out, .inr h.arrival⟩

theorem arrival_print : b.arrival p = some (.print i) ↔ b.dest p = .print i := by
  unfold arrival
  cases b.dest p <;> simp

theorem arrival_none : b.arrival p = none ↔ b.dest p = .free := by
  unfold arrival
  cases b.dest p <;> simp

theorem arrival_gate (h : b.HasOut p) :
    b.arrival p = some (.gate g) ↔ b.IsWire p ∧ (b.dst p).gate = g := by
  constructor
  · intro e
    unfold arrival at e
    cases hd : b.dest p <;> rw [hd] at e <;> cases e
    exact ⟨h.wire hd, by rw [dst_of_link hd]⟩
  · rintro ⟨hp, rfl⟩; exact hp.arrival

theorem NoLoop.not_arrival (n : b.NoLoop) (h : b.HasOut p) : b.arrival p ≠ some p.birth :=
  fun e => let ⟨hp, hg⟩ := (arrival_gate h).mp e; n _ hp hg

theorem HasOut.at_arrival (h : b.HasOut p) (e : b.arrival p = some v) :
    b.AtVertex v p := ⟨h, .inr e⟩

theorem at_print : b.AtVertex (.print i) p ↔ b.Prints p i := by
  simp only [AtVertex, Port.birth, arrival_print, false_or, Prints, reduceCtorEq]

theorem at_gate :
    b.AtVertex (.gate g) p ↔ b.HasOut p ∧ (g = p.gate ∨ (b.IsWire p ∧ g = (b.dst p).gate)) := by
  apply and_congr_right
  intro h
  rw [Port.birth, Vertex.gate.injEq, arrival_gate h, eq_comm (a := (b.dst p).gate)]

theorem AtVertex.out (h : b.AtVertex v p) : b.HasOut p := h.1

theorem AtVertex.vertex (h : b.AtVertex v p) (w : b.WF) : b.HasVertex v := by
  cases v with
  | print => trivial
  | gate =>
    rcases at_gate.mp h with ⟨hp, rfl | ⟨hp, rfl⟩⟩
    · exact hp.1
    · exact (hp.dst w).1

/-! ## Tracks vs local ports -/

theorem localPort_birth (b : Board) (p : Port) : b.localPort p.gate p = p :=
  ite_eq_left rfl

theorem IsWire.localPort_dst (h : b.IsWire p) (n : b.NoLoop) :
    b.localPort (b.dst p).gate p = b.dst p := ite_eq_right (n _ h)

theorem HasOut.track (h : b.HasOut p) : b.track p = p := by
  unfold Board.track; rw [ite_eq_left h]

theorem HasIn.track (h : b.HasIn p) (w : b.WF) : b.track p = b.src p := by
  unfold Board.track; rw [ite_eq_right (w.separate _ h)]

theorem IsWire.track_dst (h : b.IsWire p) (w : b.WF) : b.track (b.dst p) = p :=
  ((h.dst w).track w).trans (h.src_dst w)

theorem HasIn.at_src (h : b.HasIn p) (w : b.WF) : b.AtVertex (.gate p.gate) (b.src p) := by
  have := (h.src w).at_dst
  rwa [h.dst_src w] at this

theorem HasIn.localPort_src (h : b.HasIn p) (w : b.WF) (n : b.NoLoop) :
    b.localPort p.gate (b.src p) = p := by
  have := (h.src w).localPort_dst n
  rwa [h.dst_src w] at this

theorem HasPort.track (h : b.HasPort p) (w : b.WF) : b.AtVertex (.gate p.gate) (b.track p) := by
  rcases h with h | h
  · rw [h.track w]
    exact h.at_src w
  · rw [h.track]
    exact h.at_birth

theorem HasPort.localPort_track (h : b.HasPort p) (w : b.WF) (n : b.NoLoop) :
    b.localPort p.gate (b.track p) = p := by
  rcases h with h | h
  · rw [h.track w, h.localPort_src w n]
  · rw [h.track, localPort_birth]

private theorem AtVertex.of_ne (h : b.AtVertex (.gate g) p) (ne : g ≠ p.gate) :
    b.IsWire p ∧ g = (b.dst p).gate :=
  (at_gate.mp h).2.resolve_left ne

theorem AtVertex.localPort_gate (h : b.AtVertex (.gate g) p) : (b.localPort g p).gate = g := by
  unfold localPort
  split
  · exact Eq.symm ‹g = p.gate›
  · exact (h.of_ne ‹_›).2.symm

theorem AtVertex.localPort (h : b.AtVertex (.gate g) p) (w : b.WF) :
    b.HasPort (b.localPort g p) := by
  unfold Board.localPort
  split
  · exact h.out.port
  · exact ((h.of_ne ‹_›).1.dst w).port

theorem AtVertex.track_localPort (h : b.AtVertex (.gate g) p) (w : b.WF) :
    b.track (b.localPort g p) = p := by
  unfold Board.localPort
  split
  · exact h.out.track
  · exact (h.of_ne ‹_›).1.track_dst w

/-! ## Pieces -/

theorem HasPiece.vertex (h : b.HasPiece k) (w : b.WF) : b.HasVertex k.vertex := by
  rcases k with ⟨_, _ | _⟩
  · exact h
  · exact AtVertex.vertex h w

theorem in_none : b.InPiece ⟨v, none⟩ p ↔ b.AtVertex v p :=
  ⟨And.left, fun h => ⟨h, .inl rfl⟩⟩

theorem in_some : b.InPiece ⟨v, some q⟩ p ↔ b.AtVertex v q ∧ p = q := by
  constructor
  · rintro ⟨h, h'⟩
    rcases h' with _ | e
    · contradiction
    cases e
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, .inr rfl⟩

theorem AtVertex.in_none (h : b.AtVertex v p) : b.InPiece ⟨v, none⟩ p :=
  Board.in_none.mpr h

theorem AtVertex.in_leg (h : b.AtVertex v p) : b.InPiece ⟨v, some p⟩ p :=
  in_some.mpr ⟨h, rfl⟩

theorem InPiece.atVertex (h : b.InPiece k p) : b.AtVertex k.vertex p := h.1

theorem InPiece.out (h : b.InPiece k p) : b.HasOut p := h.1.1

theorem InPiece.piece (h : b.InPiece k p) (w : b.WF) : b.HasPiece k := by
  rcases k with ⟨_, _ | _⟩
  · exact h.1.vertex w
  · exact (in_some.mp h).1

/-! ## Finite sets -/

variable (b)

def inputs : Finset Port :=
  b.gates.biUnion fun g => (b.node g).ins.image (Port.mk g)

def outputs : Finset Port :=
  b.gates.biUnion fun g => (b.node g).outs.image (Port.mk g)

def ports : Finset Port := b.inputs ∪ b.outputs

def vertices : Finset Vertex :=
  insert (.print false) (insert (.print true) (b.gates.image .gate))

def verticesOn (p : Port) : Finset Vertex :=
  match b.arrival p with
  | some v => {p.birth, v}
  | none => {p.birth}

def pieces : Finset Piece :=
  (b.vertices.image fun v => ⟨v, none⟩) ∪
  b.outputs.biUnion fun p => (b.verticesOn p).image fun v => ⟨v, some p⟩

variable {b}

theorem mem_inputs : p ∈ b.inputs ↔ b.HasIn p := by
  cases p; simp [inputs, HasIn]

theorem mem_outputs : p ∈ b.outputs ↔ b.HasOut p := by
  cases p; simp [outputs, HasOut]

theorem mem_ports : p ∈ b.ports ↔ b.HasPort p :=
  Finset.mem_union.trans (or_congr mem_inputs mem_outputs)

theorem mem_vertices : v ∈ b.vertices ↔ b.HasVertex v := by
  cases v with
  | print i => cases i <;> simp [vertices, HasVertex]
  | gate => simp [vertices, HasVertex]

theorem mem_verticesOn :
    v ∈ b.verticesOn p ↔ v = p.birth ∨ b.arrival p = some v := by
  unfold verticesOn
  cases b.arrival p with
  | none => simp
  | some v' => simp [eq_comm (a := v')]

theorem mem_pieces : k ∈ b.pieces ↔ b.HasPiece k := by
  rcases k with ⟨_, _ | _⟩
  · simp [pieces, mem_vertices, HasPiece]
  · simp [pieces, mem_outputs, HasPiece, AtVertex, ← mem_verticesOn]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board
