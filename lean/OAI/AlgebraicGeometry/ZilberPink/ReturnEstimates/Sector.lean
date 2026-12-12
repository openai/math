module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Place

/-!
# Open sectors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence.Groups _root_.Topology

theorem sector_nhds {i : FI} {X : AffineSystem i} (good : X.Good) {j x}
    (hx : x ∈ X.U j) : X.U j ∈ 𝓝[X.base] x := by
  rw [nhdsWithin_eq_map_subtype_coe (good.subset_base _ hx)]
  exact (good.isOpen j).mem_nhds hx

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
