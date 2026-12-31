module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef

/-!
# Further properties of a collapse patch

The core has all its past (down to the base), and a clock there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CollapsePatch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter

variable {S : ST} (P : CollapsePatch S)

/-- Tending to the tip, in the future. -/
def ToTip (x : ℝ → S) (I : Set ℝ) : Prop :=
  ∀ T : ℝ, ∀ᶠ s in map (Subtype.val : I → ℝ) atTop,
    ∃ τ ≥ T, P.Located (x s) τ

/-- The core is above the base and contains all of its past back down
to the base. Moreover, its clock respects causality, can run backwards,
and captures crossings from below. -/
structure Rooted (base : Set S) : Prop where
  above : ∀ ⦃p τ⦄, P.Located p τ → p ∈ S.J base
  down : ∀ ⦃p q τ⦄, p ∈ S.J base → S.Le p q → P.Located q τ →
    ∃ t ≤ τ, P.Located p t
  mono : ∀ ⦃p q t τ⦄, P.Located p t → P.Located q τ → S.Le p q → t ≤ τ
  before : ∀ ⦃p q τ⦄, p ∉ S.J base → S.Le p q → P.Located q τ →
    ∃ z, P.Located z 0 ∧ S.Le p z ∧ S.Le z q
  earlier : ∀ ⦃p t τ⦄, P.Located p τ → t ∈ Icc 0 τ →
    ∃ z, P.Located z t ∧ S.Le z p

/-- No signals from late times to a fixed compact set. -/
def Escape : Prop :=
  ∀ K ⊆ S.pts, IsCompact K →
    ∀ᶠ τ in atTop, ∀ p, P.Located p τ → ∀ q ∈ K, ¬ S.Le p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CollapsePatch
