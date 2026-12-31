module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild

/-!
# The board associated to a layout

Transport port lookups and wires between the layout and board; quantitative
equipment conditions on the installed board.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth.Layout

variable {l : Layout} {g : Gate} {a : Addr}

/-- Socket at an input port. -/
def takesAt (l : Layout) (p : Port) : Socket :=
  (l.get p.gate).consumes p.label

/-- Socket of a wire. -/
def givesAt (l : Layout) (p : Port) : Socket :=
  (l.get p.gate).sends p.label

/-- Producer port of a socket. -/
def source (l : Layout) (s : Socket) : Port :=
  (l.send s).1.port (l.send s).2

/-- Consumer port of a socket. -/
def target (l : Layout) (s : Socket) : Port :=
  (l.recv s).1.port (l.recv s).2

theorem port_get {p : Port} (hp : p.gate ∈ l.board.gates) :
    (l.get p.gate).port p.label = p :=
  Port.ext (get_spec hp).2 rfl

namespace Wired
variable (w : l.Wired)
include w

theorem node_eq (hg : g ∈ l) :
    l.board.node g.addr = l.node g :=
  congrArg l.node (w.get_addr hg)

theorem hasIn (hg : g ∈ l) :
    l.board.HasIn (g.port a) ↔ a ∈ g.ins := by
  change (g.addr ∈ _ ∧ a ∈ (l.board.node g.addr).ins) ↔ _
  rw [w.node_eq hg, and_iff_right (addr_mem hg)]
  rfl

theorem hasOut (hg : g ∈ l) :
    l.board.HasOut (g.port a) ↔ a ∈ g.outs := by
  change (g.addr ∈ _ ∧ a ∈ (l.board.node g.addr).outs) ↔ _
  rw [w.node_eq hg, and_iff_right (addr_mem hg)]
  rfl

theorem hasPort (hg : g ∈ l) :
    l.board.HasPort (g.port a) ↔ a ∈ g.ports :=
  (or_congr (w.hasIn hg) (w.hasOut hg)).trans Finset.mem_union.symm

theorem label (hg : g ∈ l) :
    l.optic.label (g.port a) = g.label a :=
  congrArg (fun k : Gate => k.label a) (w.get_addr hg)

theorem chirp (hg : g ∈ l) :
    l.optic.chirp (g.port a) = g.chirp a :=
  congrArg (fun k : Gate => k.chirp a) (w.get_addr hg)

theorem tx (hg : g ∈ l) :
    l.optic.tx (g.port a) = g.tx a :=
  congrArg (fun k : Gate => k.tx a) (w.get_addr hg)

theorem dest_eq (hg : g ∈ l) :
    l.board.dest (g.port a) = l.dest (g.emits a) :=
  congrArg (fun k : Gate => l.dest (k.emits a)) (w.get_addr hg)

theorem prints (hg : g ∈ l) {i : Bool} :
    l.board.Prints (g.port a) i ↔ g.Prints a i := by
  unfold Board.Prints Gate.Prints
  rw [w.hasOut hg, w.dest_eq hg]
  cases g.emits a <;> simp [dest]

theorem printing (hg : g ∈ l) :
    l.board.Printing (g.port a) ↔ g.Printing a :=
  exists_congr fun _ => w.prints hg

theorem shift (hg : g ∈ l) :
    l.board.shift (g.port a) = g.shift a := by
  unfold Board.shift Gate.shift
  rw [w.dest_eq hg]
  cases g.emits a <;> rfl

theorem link_dest (hg : g ∈ l) (ha : a ∈ g.links) :
    l.board.dest (g.port a) = .link (l.target (g.sends a)) (g.shift a) := by
  rw [w.dest_eq hg, (Gate.mem_links.mp ha).2]
  rfl

theorem wire (hg : g ∈ l) :
    l.board.IsWire (g.port a) ↔ a ∈ g.links := by
  constructor
  · rintro ⟨ho, hd⟩
    refine Gate.mem_links.mpr ⟨(w.hasOut hg).mp ho, ?_⟩
    rw [w.dest_eq hg] at hd
    unfold Gate.sends Gate.shift
    generalize g.emits a = e at hd
    cases e
    · cases hd
    · cases hd
    · rfl
  · intro ha
    exact ((w.hasOut hg).mpr (Gate.mem_links.mp ha).1).wire (w.link_dest hg ha)

theorem takesAt_port (hg : g ∈ l) :
    l.takesAt (g.port a) = g.consumes a :=
  congrArg (fun k : Gate => k.consumes a) (w.get_addr hg)

theorem givesAt_port (hg : g ∈ l) :
    l.givesAt (g.port a) = g.sends a :=
  congrArg (fun k : Gate => k.sends a) (w.get_addr hg)

theorem dst (hg : g ∈ l) (ha : a ∈ g.links) :
    l.board.dst (g.port a) = l.target (g.sends a) :=
  Board.dst_of_link (w.link_dest hg ha)

theorem target_consumes (hg : g ∈ l) (ha : a ∈ g.ins) :
    l.target (g.consumes a) = g.port a := by
  unfold target
  rw [w.recv_consumes hg ha]

theorem source_sends (hg : g ∈ l) (ha : a ∈ g.links) :
    l.source (g.sends a) = g.port a := by
  unfold source
  rw [w.send_sends hg ha]

variable {p : Port}

theorem wire_label (h : l.board.IsWire p) : p.label ∈ (l.get p.gate).links :=
  (w.wire (get_spec h.out.1).1).mp (by rwa [port_get h.out.1])

theorem wire_socket (h : l.board.IsWire p) :
    l.givesAt p ∈ l.gives ∧ l.source (l.givesAt p) = p ∧
    l.target (l.givesAt p) = l.board.dst p := by
  have hg := (get_spec h.out.1).1
  have ha := w.wire_label h
  exact ⟨sends_mem hg ha, (w.source_sends hg ha).trans (port_get h.out.1),
    (w.dst hg ha).symm.trans (congrArg _ (port_get h.out.1))⟩

theorem input_socket (h : l.board.HasIn p) :
    l.takesAt p ∈ l.gives ∧ l.target (l.takesAt p) = p := by
  have hg := (get_spec h.1).1
  rw [← w.balance]
  exact ⟨consumes_mem hg h.2, (w.target_consumes hg h.2).trans (port_get h.1)⟩

theorem target_spec {s : Socket} (hs : s ∈ l.gives) :
    l.board.HasIn (l.target s) ∧ l.takesAt (l.target s) = s := by
  rw [← w.balance] at hs
  obtain ⟨hg, ha, he⟩ := recv_spec hs
  exact ⟨(w.hasIn hg).mpr ha, (w.takesAt_port hg).trans he⟩

theorem source_spec {s : Socket} (hs : s ∈ l.gives) :
    l.board.IsWire (l.source s) ∧ l.givesAt (l.source s) = s ∧
    l.board.dst (l.source s) = l.target s := by
  obtain ⟨hg, ha, he⟩ := send_spec hs
  exact ⟨(w.wire hg).mpr ha, (w.givesAt_port hg).trans he,
    (w.dst hg ha).trans (congrArg _ he)⟩

theorem takesAt_dst (h : l.board.IsWire p) :
    l.takesAt (l.board.dst p) = l.givesAt p := by
  rw [← (w.wire_socket h).2.2]
  exact (w.target_spec (w.wire_socket h).1).2

end Wired
end Fifth.Layout
end

namespace Fifth

theorem Small.mono {n m : ℋ ℕ} (h : Small m) (le : Ev (n ≤ m)) : Small n := by
  intro c hc
  evt [le, h c hc] with hle hm
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hm ⊢
  exact (Nat.cast_le.mpr hle).trans hm

private theorem board_card_ports (l : Layout) :
    l.board.ports.card ≤ ∑ a ∈ l.board.gates, (l.get a).ports.card := by
  let parts := fun a => (l.get a).ports.image (Port.mk a)
  have sub : l.board.ports ⊆ l.board.gates.biUnion parts := by
    intro p hp
    have h := Board.mem_ports.mp hp
    refine Finset.mem_biUnion.mpr ⟨p.gate, h.gate, Finset.mem_image.mpr
      ⟨p.label, Finset.mem_union.mpr ?_, rfl⟩⟩
    exact Or.imp (fun hi => hi.2) (fun ho => ho.2) h
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))

end Fifth

/-! ## Installed layout -/

namespace Ep

open Fifth
variable [Epoch]

theorem get_onBoard {a : ℋ Addr} (h : Ev (a ∈ board.gates)) : OnBoard (layout.get a) := by
  evt [h]
  exact (Layout.get_spec h).1

variable [Designed]

theorem gates_small : Fifth.Small board.gates.card := by
  apply design_ok.size.mono
  evt []
  simpa only [Multiset.card_map] using! Multiset.toFinset_card_le (layout.map Gate.addr)

theorem ports_small : Fifth.Small board.ports.card :=
  Small.mono (Small.sum (f := fun a => (layout.get a).ports.card)
    gates_small (fun _ h => (get_onBoard h).valid.ports)) <| by
    evt []
    exact board_card_ports layout

theorem port_chirp (p : ℋ Port) (h : Ev (board.HasPort p)) :
    ChirpBound χ (optic.chirp p) := by
  have hg : Ev (p.gate ∈ board.gates) := by evt [h]; exact h.gate
  apply (get_onBoard hg).valid.chirp p.label
  evt [h]
  exact Finset.mem_union.mpr (Or.imp (fun hi => hi.2) (fun ho => ho.2) h)

theorem wire_gate {p : ℋ Port} (h : Ev (board.IsWire p)) :
    OnBoard (layout.get p.gate) ∧ Ev (p.label ∈ (layout.get p.gate).links) := by
  refine ⟨get_onBoard (by evt [h]; exact h.out.1), ?_⟩
  evt [h, design_ok.wired] with hw w
  exact w.wire_label hw

theorem wire_tx (p : ℋ Port) (h : Ev (board.IsWire p)) : TxValid (optic.tx p) :=
  (wire_gate h).1.valid.tx p.label (wire_gate h).2

theorem wire_delay (p : ℋ Port) (h : Ev (board.IsWire p)) :
    Ev (1 ≤ delay (board.shift p) ∧ delay (board.shift p) ≤ 2.05 * b) := by
  obtain ⟨hg, ha⟩ := wire_gate h
  evt [h, ha, design_ok.wired, hg, hg.discipline] with hp ha w hg d
  have e := w.shift (a := p.label) hg
  rw [Layout.port_get hp.out.1] at e
  unfold board
  rw [e]
  exact d.delay _ ha

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
