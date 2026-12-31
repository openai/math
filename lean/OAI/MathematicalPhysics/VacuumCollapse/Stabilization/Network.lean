module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.GraphDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Graph

/-!
# A circuit containing the requested network

Use one (dummy) logic gate and wire its output to each of its inputs.
On the private body of one wire, take distinct nodes in order as the
prescribed vertices and shortcut links (of distinct colors) as the
prescribed edges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Network

set_option autoImplicit false
@[expose] public section

open SmoothBranching.Code

def gate : Gate := ⟨false, .ordinary, 0⟩
def wire (i : Fin 4) : Wire := ⟨gate, ⟨gate, i⟩, 0⟩

variable (G : Network)

def circuit : Circuit where
  gates := {gate}
  wires := Finset.univ.image wire
  bodyLen _ := G.vertices + 1
  tailLen _ := 1
  shortcuts := G.edges

theorem wire_mem (i) : wire i ∈ G.circuit.wires :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem valid : G.circuit.Valid where
  src h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
    exact (G.circuit.mem_emitters).mpr
      ⟨Finset.mem_singleton_self gate, show gate.Emits from nofun⟩
  dst h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
    exact G.circuit.mem_terms.mpr (Finset.mem_singleton_self gate)
  wired h := ⟨wire 0, G.wire_mem _, (Finset.mem_singleton.mp (G.circuit.mem_emitters.mp h).1).symm⟩
  fed := by
    rintro ⟨g, i⟩ h
    have hg : g = gate := Finset.mem_singleton.mp (G.circuit.mem_terms.mp h)
    subst g
    exact ⟨_, G.wire_mem i, rfl⟩
  bank h := by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; rfl
  transfer h := by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; exact nofun
  body_pos _ := Nat.succ_pos _
  tail_pos _ := Nat.succ_pos _
  len_eq _ _ _ _ := rfl

def vertex (i : Fin G.vertices) : Node := .body (wire 0) i

def edge (e : Fin G.edges) : Link :=
  .shortcut (wire 0) (G.src e) (G.dst e) e

theorem vertex_mem (i) : G.vertex i ∈ G.circuit.nodes :=
  G.circuit.body_mem.mpr ⟨G.wire_mem _, Nat.lt_succ_of_lt i.isLt⟩

theorem edge_mem (e) : G.edge e ∈ G.circuit.links :=
  G.circuit.shortcut_mem (G.wire_mem _) (G.lt e) (Nat.lt_succ_of_lt (G.dst e).isLt) e.isLt

theorem vertex_injective : Function.Injective G.vertex :=
  fun _ _ h => Fin.ext (Node.body.inj h).2

theorem edge_injective : Function.Injective G.edge :=
  fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Link.color h))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Network
