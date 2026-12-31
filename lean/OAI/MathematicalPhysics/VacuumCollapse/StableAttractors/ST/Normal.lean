module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef

/-!
# Normal patch
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable (S : ST)

/-- A normal patch: a variable-basepoint inverse exponential on `V`.
The joining short segments need not stay in `V`. -/
structure Normal (k : ℕ∞) (V : Set S) (L : S → S → X 4) : Prop where
  relOpen : RelOpen S.pts V
  interior : ∀ ⦃p⦄, p ∈ V → S.Interior p
  self : ∀ ⦃p⦄, p ∈ V → L p p = 0
  times : ∀ ⦃p q⦄, p ∈ V → q ∈ V → 1 ∈ S.times p (L p q)
  path : ∀ ⦃p q⦄, p ∈ V → q ∈ V →
    ∀ t ∈ Icc (0:ℝ) 1, S.Interior (S.shoot p (L p q) t)
  exp : ∀ ⦃p q⦄, p ∈ V → q ∈ V → S.exp p (L p q) = q
  inv : ∀ ⦃p q⦄, p ∈ V → q ∈ V → ∀ᶠ v in 𝓝 (L p q), L p (S.exp p v) = v
  reg : ∀ ⦃p q⦄, p ∈ V → q ∈ V → S.FuncAt k (L p) q
  reg_exp : ∀ ⦃p q⦄, p ∈ V → q ∈ V → S.PlotAt k (S.exp p) univ (L p q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
