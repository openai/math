module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Network
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Extracting a ray network

For IV.A we need a finite directed acyclic multigraph of periodic rays
and connecting rays in the interior. Nothing says these should be
all the periodic rays or connections! We embed it as part of a
slightly richer optical request compatible with the inherited library:

* Use topological numbering (`Network` in `Defs`).
* Use a dummy circuit with a long enough wire: its body nodes already
  come with a topological order. The circuit API allows “shortcut”
  links between any two of them in order. See `Circuit` for the
  embedding, including colored links so we get all parallel edges.
* Use the plain design of `Design` for prescribing optical data here.

Once the marked geometry is available for this circuit, the chosen
nodes give the requested periodic rays; the ray of a shortcut cord
has ends on the rays at the corresponding vertices. We simply read
these off, transferring through conformal rescaling (`field` itself
is invariant, being the time-parametrized Hamiltonian flow on the
null cone).

The vertices are distinct even in normalized phase, with continuous-
time orbits periodic (period P); they are even periodic in full phase.
Asymptotics are for normalized phase, in forward time to the target
ray and backward time to the source ray. Connecting rays are distinct
in normalized phase even modulo echo. Since position history determines
the momentum *direction*, distinctness here in particular gives distinct
spacetime rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

open SmoothBranching

open Set

/-- Reading an all-time bicharacteristic in an open region with the
same conformal class. -/
public theorem LightRay.of_lives {g g' : V 4 → Mat 4 4}
    {D : Set (V 4)} {s : ℝ} {e : Bichar.Phase} (hD : IsOpen D)
    (hc : ∀ z ∈ D, ∃ r : ℝ, 0 < r ∧ g' z = r • g z)
    (hl : ∀ t, Bichar.Lives g s e t)
    (hi : ∀ t, tx t (Bichar.ray g s e t).1 ∈ D) :
    LightRay g' D (Bichar.ray g s e) := by
  intro t
  refine ⟨?_, (hl t).finish.2, hi t⟩
  rw [Bichar.field_conformal (g := g)]
  · exact (hl t).deriv
  · exact Filter.eventually_of_mem (hD.mem_nhds (hi t)) hc

open SmoothBranching.Bichar SmoothBranching.Code SmoothBranching.Hb SmoothBranching.Geometry

variable [EndAPI] [DAGAPI] (G : Network)

public theorem Network.realized_of_marked
    {P R : ℝ} {g g' : V 4 → Mat 4 4} {D : Set (V 4)}
    {h : Sheet} {src sink : ℝ → V 3} {p : Program}
    (m : MarkedGeo G.circuit P R g h src sink p)
    (hD : IsOpen D)
    (hc : ∀ z ∈ D, ∃ r : ℝ, 0 < r ∧ g' z = r • g z)
    (hi : {z | h.gap z < 0} ⊆ D) :
    G.Realized P g' D := by
  let b i := p.bridge (G.vertex i)
  let w e : Cord := .link (G.edge e)
  have hw e : w e ∈ G.circuit.cords :=
    G.circuit.link_mem_cords.mpr (G.edge_mem e)
  have hb i : ClosedRay P g (b i) := m.dag.closedRay (G.vertex_mem i)
  have past e : EndsAt g .unstable (b (G.src e)) (p.time (w e)) (p.ray (w e)) :=
    (m.marks.socket (.link (G.edge e) .unstable)
      (G.circuit.link_mem_sockets.mpr (G.edge_mem e))).toEndsAt
  have fut e : EndsAt g .stable (b (G.dst e)) (p.time (w e)) (p.ray (w e)) :=
    (m.marks.socket (.link (G.edge e) .stable)
      (G.circuit.link_mem_sockets.mpr (G.edge_mem e))).toEndsAt
  have lives e t := (m.dag.whole (G.vertex_mem (G.dst e)) (fut e) t).lives
  refine ⟨fun i => ray g 0 (b i), fun e => ray g (p.time (w e)) (p.ray (w e)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨LightRay.of_lives hD hc (hb i).complete
      (fun t => hi (m.dag.inside _ (G.vertex_mem i) t)), (hb i).periodic_ray⟩
  · intro i j he
    have he' : b i = b j := (hb i).zero.symm.trans (he.trans (hb j).zero)
    exact G.vertex_injective (m.dag.distinct (G.vertex_mem i) (G.vertex_mem j) he')
  · intro e
    refine ⟨LightRay.of_lives hD hc (lives e) ?_, (past e).tends, (fut e).tends⟩
    intro t
    exact hi (m.dag.within (G.vertex_mem (G.dst e))
      ((EndAPI.endsAt_ray (lives e t)).mpr (fut e)))
  · intro e e' n t he
    obtain ⟨he', hn⟩ := (m.cord (hw e)).unique (n := n) (hw e') (lives e t) (lives e' _) he
    exact ⟨G.edge_injective (Cord.link.inj he'), hn⟩

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
