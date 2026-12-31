module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Match coordinate metrics to ambient metrics

We describe metrics in chambers in the specific chamber chart, on the indicated
coordinate region. Matching of time orientation uses `ofSlice` (zeroth coordinate
future-increasing). We distinguish pointwise and germ matching conditions; only
the pointwise condition need be imposed at certain finite-regularity seam points.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

open Filter Set
open scoped Topology

variable {M : Mfd 4}

def BoxMatch (g : Lor M) (e : OpenPartialHomeomorph M (V 4)) (C : Set (V 4))
    (a : V 4 → Mat 4 4) : Prop :=
  EqOn (g.inChart e).cone (Lor.ofSlice a).cone C

def BoxMatchGerm (g : Lor M) (e : OpenPartialHomeomorph M (V 4)) (C : Set (V 4))
    (a : V 4 → Mat 4 4) : Prop :=
  ∀ p ∈ C, (g.inChart e).cone =ᶠ[𝓝 p] (Lor.ofSlice a).cone

variable {g : Lor M} {e : OpenPartialHomeomorph M (V 4)} {C : Set (V 4)} {a : V 4 → Mat 4 4}

theorem BoxMatchGerm.boxMatch (h : BoxMatchGerm g e C a) :
    BoxMatch g e C a :=
  fun _ hp => (h _ hp).eq_of_nhds

theorem BoxMatch.mat (h : BoxMatch g e C a) :
    EqOn (g.inChart e).mat a C :=
  fun _ hp => congrArg Cone.g (h hp)

theorem BoxMatchGerm.mat (h : BoxMatchGerm g e C a) (p : V 4) (hp : p ∈ C) :
    (g.inChart e).mat =ᶠ[𝓝 p] a :=
  (h p hp).fun_comp Cone.g

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
