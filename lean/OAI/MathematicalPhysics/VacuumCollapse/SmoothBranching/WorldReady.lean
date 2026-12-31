module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalCBG

/-!
# Data and exterior of a workspace

`Ready` describes an assembled continuation before locating the predictable part or
the Cauchy horizon. In addition to the structural facts of `Base`, it records
the data surface, box matching to I, the completed face at Scri and vacuum
properties. In particular there is an upper smooth-lift criterion like the
physical one of Am2.2, here phrased for the sharp cut.

Here `k` will be one order above the requested physical regularity (or ∞). Additional
hypotheses specific to the closed-face and crease constructions are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace World.Workspace

/-- Smooth physical germ (regularity here always refers to the physical metric). -/
def Smooth (w : Workspace) (x : w.N) : Prop :=
  ∃ U : Set w.N, x ∈ U ∧ w.g.Regular ∞ U

/-- A continuation carrying vacuum, the original data surface, the I chart,
and a conformal completion. The past half copies that of a maximal development:
we record only that on any open set containing that half we have `PastMax`.

Smoothness is known in Past and I; above the fold it suffices to have smoothness
on the fold feet in the (physical) causal past. This criterion is vacuous at
points on the sharp fold itself (the point is its own foot).
-/
structure Ready (w : Workspace) (k : ℕ∞ω) (d : Data) (gi : V 4 → Mat 4 4)
    (F : Sky w.N) : Prop extends w.Good where
  vacuum : w.g.Vacuum k w.P
  past : ∀ M, IsOpen M → w.Past ⊆ M → w.g.PastMax M w.σ
  embedding : IsEmbedding w.σ
  cd : CdOn (flat 3) w.N ∞ w.σ univ
  spacelike : ∀ x, ((w.g.data w.σ).h x).PosDef
  data : w.g.data w.σ = d
  i_match : BoxMatchGerm w.g w.ic iCoords gi
  past_smooth : ∀ ⦃x⦄, x ∈ w.Past → w.Smooth x
  i_smooth : ∀ ⦃x⦄, x ∈ w.I → w.Smooth x
  lift : ∀ ⦃y⦄, y ∈ w.P ∩ w.Upper →
    (∀ ⦃x⦄, w.fold x = 0 → w.h.Causal w.P x y → w.Smooth x) → w.Smooth y
  sky : F.Ok w.g w.h w.P w.D

end World.Workspace

/-! ### Run stages -/

class Skies [Worlds] where
  sky : ∀ n, Sky (Worlds.w n).N

/-- Common exterior properties, creased case. -/
class OutdoorC [Run] [Chambers] [Worlds] [Skies] : Prop where
  ready : ∀ᶠ n in atTop,
    (Worlds.w n).Ready ∞ (Run.d n) (Chambers.gi n) (Skies.sky n)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
