module

public import OAI.AlgebraicGeometry.ZilberPink.Degree
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient

/-!
# Forms and weightCondition

Output interface for pure descent, Forms part (Zilber–Pink §P variant).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG _root_.AlgebraicGeometry.PSpace

variable {s : PureDomain}

/-- A separating system of automorphic forms with algebraicity
properties, and satisfying weightCondition. -/
structure Forms (V : PeriodQuotient s) [QForm V.X] where
  L : FlagLine s
  ι : Type
  [fin : Fintype ι]
  f : ι → s.D → (L.m → ℂ)
  form (i) : L.Form V.Γ (f i)

  /-- Associated projective map; no base points. -/
  φ : V.X → CP ι
  qmorph : QMorph φ
  injective : Function.Injective φ
  rep (d) : ∃ c, Rep (φ (V.p d)) c ∧
    ∃ v ∈ L.line d, v ≠ 0 ∧ ∀ i, f i d = c i • v

  ratio (g) : g ∈ s.H → ∀ d i j, f i d ≠ 0 →
    ∃ c : ℂ, IsAlgebraic (fld (V.p d)) c ∧
      L.R (s.r g⁻¹) *ᵥ f j (g • d) = c • f i d

  weightCondition (g) : g ∈ s.H → ∀ q : ℚ, 1 < |q| →
    (∃ v, v ≠ 0 ∧ s.r g *ᵥ v = (q:ℂ) • v) →
    ∀ d (K : IntermediateField ℚ ℂ), [FiniteDimensional ℚ K] →
      ¬ ∀ n : ℕ, ∃ v, Rep (φ (V.p (g^n • d))) v ∧ ∀ i, v i ∈ K

attribute [instance] Forms.fin

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
