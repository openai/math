module

public import OAI.NumberTheory.Langlands.BlochKato.CentralRecord
public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity

/-!
# Stationary multiplicity formula

Direct statement (`art:stationary`). Apply to `T.heightRep` via
`T.centralRecord`, `T.centralMultiplicity`. Here the harmonic
left action is the normalized one.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open GlobalLanglandsGroup _root_.Filter

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [HasLoc K]

theorem stationaryFormula (record : CentralRecord K)
    (H : HilbRep (TimeGroup K)) [CentralMultiplicity H]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (g : X.Geometric) (w : X.HasWeight ι (-1)) :
    let R := (centralParam K e ι X).rep
    let M := R.ρ.IntertwiningMap (H.resTime (KF K e)).rep
    (R.dim = X.dim ∧
     (∀ t, R.ρ (t,1) = 1) ∧
     ∀ Y : FRep ℂ (ZF K e),
      Y.Iso R ↔ Y.UNITARY ∧
        ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ frobs K e v,
          Y.roots z = (X.roots v.gFrob).map fun a => Real.sqrt v.q * ι a) ∧
    FiniteDimensional ℂ M ∧ (Module.finrank ℂ M : ℤ) = X.ordL ι ∅ := by
  intro R M
  have r := record e ι X g w
  exact ⟨r, CentralMultiplicity.mult e g w R
    ((r.2.2 R).mp (.refl _)).1 (.inl (Param.char_rep _))⟩

end OAI.NumberTheory.Langlands.BlochKato
