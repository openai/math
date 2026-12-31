module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic

/-!
# Marked spacetimes

The underlying structure for developments and the arrows between them.
See `Geo.MG.Def` for the actual development predicates. As usual for
our atlas API, we define the structure without hypotheses; we have
in mind a smooth initial three-manifold and classical spacetimes.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

/-- A spacetime with a marking of initial points. -/
structure Dev (M : Atlas 3) extends ST where
  mark : M → Pt

instance {M : Atlas 3} : CoeSort (Dev M) Type where coe D := D.Pt

namespace Dev

variable {M : Atlas 3}

/-- Image of the marking (initial surface). -/
def base (D : Dev M) : Set D := D.mark '' M.pts

/-- Unit future normal along the marking. -/
def n (D : Dev M) (p : M) : X 4 := D.normal M D.mark p

/-- Differential of the marking. -/
def dmark (D : Dev M) (p : M) : Mat 4 3 := M.diff D.toAtlas D.mark p

/-- The marking is a spacelike embedding inducing the given data
(metric and second fundamental form). -/
structure Realizes (D : Dev M) (d : CData M) : Prop where
  emb : M.Embedding D.toAtlas 40 D.mark
  space : D.Spacelike M D.mark
  h : EqOn (D.induced M D.mark).1 d.1 M.pts
  k : EqOn (D.induced M D.mark).2 d.2 M.pts

/-- A time-orientation-preserving isometric embedding respecting the marking.
We ask for a `C²` embedding (as elsewhere in the library); between classical
developments `C^41` is automatic. -/
structure Arrow (D E : Dev M) (f : D → E) : Prop extends D.IsoEmb E.toST f where
  marks : EqOn (f ∘ D.mark) E.mark M.pts

end Dev

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
