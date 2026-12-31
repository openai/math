module

public import OAI.NumberTheory.Langlands.Duality.EulerBasic
public import OAI.NumberTheory.Langlands.FRep.Proj
public import OAI.NumberTheory.Langlands.FRep.H0

/-! Projective devissage interface -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

/-- An additive invariant of residual representations of a finite group vanishing on
projectives is identically zero. -/
class ProjectiveDevissage : Prop where
  vanish {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    {δ : FRep (ZMod p) G → ℤ}
    (hδ : IsAdditive δ) (hproj : ∀ X, X.Proj → δ X = 0) (W) : δ W = 0
