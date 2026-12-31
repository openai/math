module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Corresponds
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Actuation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs

/-! # Identification with T_V -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

variable [PeriodRings] [HasCoeff K]
variable (K ι e X)

/-- The curve type matches the manuscript definition T_V. Indeed the P6 X for
the normalized cusp attached to V^∨ is its pullback (so trivial on time). -/
structure CurveSpec : Prop where
  weight : X.HasWeight ι (geometricWeight X) ∧ (geometricWeight X : ℚ) = -X.arithWeight
  simple : (curveType K ι e X).Simple
  cont : (curveType K ι e X).IsContinuous
  cusp : ∃ π : UCusp F X.dim,
    ∃ _ : NeZero X.dim,
      (∀ τ : UCusp F X.dim, IsobarMatch ι X.dual (-geometricWeight X) (.of τ) ↔ τ = π) ∧
      (coeff K e π).dual.rep.Iso ((curveType K ι e X).comp (MonoidHom.snd ..))

def CurveSystem : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → X.Simple → CurveSpec K ι e X

end OAI.NumberTheory.Langlands.BlochKato.GCC
