module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece

/-!
# Global causal properties
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable (S : ST)

def CausalConvex (D : Set S) : Prop :=
  ∀ ⦃p q r⦄, p ∈ D → r ∈ D → S.Le p q → S.Le q r → q ∈ D

/-- Global hyperbolicity, recording also closedness of the causal order.
We prove it from the Cauchy property (or the one-sided Cauchy property). -/
structure GH : Prop where
  strong : S.Strong
  closed : RelClosed (S.pts ×ˢ S.pts) {z : S × S | S.Le z.1 z.2}
  diamond : ∀ ⦃A B : Set S⦄, A ⊆ S.pts → IsCompact A → B ⊆ S.pts → IsCompact B →
    IsCompact (S.J A ∩ S.rev.J B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
