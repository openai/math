module

public import OAI.NumberTheory.Langlands.BlochKato.CentralParamBasic
public import OAI.NumberTheory.Langlands.Prime

/-! # Characterization of the stationary parameter -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open GlobalLanglandsGroup _root_.Filter

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [HasLoc K]

/-- For each pure weight −1 geometric coefficient X, take Y the
representative of the central parameter. This is the unique (up to
isomorphism) finite-dimensional unitary representation with prescribed
good Frobenius eigenvalues in geometric normalization: at positive log
norm, geometric Frobenius eigenvalues times positive square root of norm.
Moreover Y is trivial on the time section. -/
def CentralRecord : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)),
    X.Geometric → X.HasWeight ι (-1) →
    let Y := (centralParam K e ι X).rep
    Y.dim = X.dim ∧
    (∀ t, Y.ρ (t,1) = 1) ∧
    ∀ R : FRep ℂ (ZF K e),
      R.Iso Y ↔ R.UNITARY ∧
        ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ frobs K e v,
          R.roots z = (X.roots v.gFrob).map fun a => Real.sqrt v.q * ι a

end OAI.NumberTheory.Langlands.BlochKato
