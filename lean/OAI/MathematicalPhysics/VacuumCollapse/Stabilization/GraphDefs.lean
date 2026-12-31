module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Ray network for Theorem A

The simultaneous realization of a finite directed acyclic multigraph.
Only the requested vertices and edges are counted — we do not rule out
other periodic rays or connections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open Filter
open scoped Topology

/-- Ray in a spacetime region `D`, in spatial phase = (position, momentum).
The equation is the null bicharacteristic ODE with slice time as parameter;
the convention for the sign of momentum here is *past* after index-raising.
We use the rescaled periodic metric since this ODE only sees the null cones. -/
def LightRay (g : V 4 → Mat 4 4) (D : Set (V 4)) (q : ℝ → Bichar.Phase) : Prop :=
  ∀ t, HasDerivAt q (Bichar.field g (t, q t)) t ∧
    (q t).2 ≠ 0 ∧ tx t (q t).1 ∈ D

/-- A finite directed acyclic multigraph, with vertices numbered
in topological order. Parallel edges and isolated vertices welcome. -/
structure Network where
  vertices : ℕ
  edges : ℕ
  src : Fin edges → Fin vertices
  dst : Fin edges → Fin vertices
  lt (e) : src e < dst e

/-- Periodic rays (with no frequency gain) and links realizing the graph.
We compare phases using spatial momentum normalized to Euclidean unit length.
Parallel edges count as distinct rays even modulo echo. -/
def Network.Realized (G : Network) (P : ℝ) (g : V 4 → Mat 4 4)
    (D : Set (V 4)) : Prop :=
  ∃ (v : Fin G.vertices → ℝ → Bichar.Phase)
    (link : Fin G.edges → ℝ → Bichar.Phase),
    (∀ i, LightRay g D (v i) ∧ Function.Periodic (v i) P) ∧
    Function.Injective (fun i => Bichar.normed (v i 0)) ∧
    (∀ e, LightRay g D (link e) ∧
      Tendsto (fun t => dist (Bichar.normed (link e t))
        (Bichar.normed (v (G.src e) t))) atBot (𝓝 0) ∧
      Tendsto (fun t => dist (Bichar.normed (link e t))
        (Bichar.normed (v (G.dst e) t))) atTop (𝓝 0)) ∧
    (∀ e e' (n : ℤ) (t : ℝ),
      Bichar.normed (link e t) = Bichar.normed (link e' (t + n * P)) →
      e = e' ∧ n = 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
