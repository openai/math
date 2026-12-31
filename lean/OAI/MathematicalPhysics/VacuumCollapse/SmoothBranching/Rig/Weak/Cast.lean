module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile

/-!
# The weak array in chamber coordinates

Here are just the optical data for a request at the weak stage of design
(Ni–p). Use amplitude parameter one; 'tiny' means the smaller scale,
for metric jets.

We will need a `Reply` for any convergent sequence of parameters from
the compact family, as wavelength goes to zero. Echoes are included in
the excluded set `hot`. For kicks we only need tests at representative slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Ultra Set
open scoped Topology

structure Cast (X : Type) where
  slots : Finset ℕ
  tiny : Finset ℕ
  v : X → ℕ → Vertex
  profile : X → ℕ → Profile

namespace Cast

variable {X : Type} (c : Cast X)

def big := c.slots \ c.tiny

/-- Non-tiny vertices, echoes included. -/
def hot (P : ℝ) (x : X) : Set (V 4) :=
  {z | ∃ i ∈ c.big, ∃ k : ℤ, z = (c.v x i).x + tx (k * P) 0}

structure Good [TopologicalSpace X] (P : ℝ) (g : X → Met) (K : Set X) : Prop where
  sub : c.tiny ⊆ c.slots
  seat : ∀ x ∈ K, ∀ i ∈ c.slots, Seat (g x) (c.v x i)
  site : ∀ x ∈ K, ∀ i ∈ c.slots, (c.v x i).x ∈ tube
  cont : ∀ i ∈ c.slots, ContinuousOn (fun x => c.v x i) K
  apart : ∀ x ∈ K, ∀ i ∈ c.slots, ∀ j ∈ c.slots, ∀ k : ℤ,
    (c.v x i).x = (c.v x j).x + tx (k * P) 0 → i = j
  family : ∀ i ∈ c.slots, Profile.Family (fun x => c.profile x i) K

structure Reply (P : ℝ) (J : ℕ) (ε : Hy ℝ)
    (g₀ : Met) (g G : Hy Met) (x₀ : X) (x : Hy X) : Prop
    extends Waves J tube (c.hot P x₀) ε g₀ g G where
  kick : ∀ i ∈ c.big,
    Kick J tube (c.hot P x₀) ε g₀ g G (c.v x₀ i) (c.v x i) (c.profile x₀ i).phi
  tiny : ∀ i ∈ c.tiny,
    Tiny J ε g G (c.v x₀ i) (c.v x i) (Cyl.met (c.profile x₀ i).wave)

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak
