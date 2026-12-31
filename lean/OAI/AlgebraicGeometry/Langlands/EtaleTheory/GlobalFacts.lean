module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Rep
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Étale inputs to geometric consequences in Papers 7 and 8

These are **statements**. All for smooth proper varieties over a number field,
without connectedness or pure-dimension assumptions. For equivariant Hodge
multiplicities see separately.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open Filter CategoryTheory

variable [Cohomology] [FiniteDimensionality]

/-- Geometric, and degrees bound the HT labels. -/
class GlobalGeometric [PeriodRings] : Prop where
  geometric {F : Type} [Field F] [NumberField F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) : (X.rep l i).Geometric
  htRange {F : Type} [Field F] [NumberField F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) : (X.rep l i).HTRange (-i) 0

/-- Geometric Frobenius purity outside a finite set. -/
class GlobalPure : Prop where
  pure {F : Type} [Field F] [NumberField F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ (ι : QpBar l ≃+* ℂ), ∀ z ∈ (X.rep l i).gFrobRoots v,
      ‖ι z‖ = (v.q : ℝ) ^ ((i : ℝ) / 2)

/-- Trace of an automorphism acting by pullback, times the nth power of
geometric Frobenius. Intended outside finitely many places. -/
def Var.traceFrob {F : Type} [Field F] [NumberField F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) (g : End X.obj) (v : FinPlace F) (n : ℕ) :
    QpBar l :=
  LinearMap.trace _ _ ((Var.repMap l i g).toLinearMap ∘ₗ (X.rep l i).ρ (v.gFrob ^ n))

/-- ℚ compatibility of traces, also with finite order automorphisms. -/
class GlobalTrace : Prop where
  compatible {F : Type} [Field F] [NumberField F] (X : Var F) (i : ℕ)
    (g : End X.obj) (hg : IsOfFinOrder g)
    (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime] :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n →
      ∃ t : ℚ, X.traceFrob l i g v n = t ∧ X.traceFrob l' i g v n = t

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
