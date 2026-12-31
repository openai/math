module

public import OAI.NumberTheory.Langlands.BlochKato.Channel
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp
public import OAI.NumberTheory.Langlands.FRep.Extension

/-!
# SR arithmetic budget target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open GlobalLanglandsGroup

namespace SR

variable [PeriodRings] [LocalWDData]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

/-- Recording the Book with its arithmetic response data in the positive
list length case of the rational upper-bound proof. -/
def Royalties : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ},
    X.Geometric → X.Simple → X.HasWeight ι (-1) →
    ∀ {m : ℕ}, 0 < m → ∀ c : Fin m → X.Z1,
      (∀ i, (c i).extension.Geometric) →
      LinearIndependent (QpBar p) (X.mkH1 ∘ c) →
      let n := X.dim
      let b := (X.ordL ι ∅ : ℝ) / n
      0 < n ∧ 0 ≤ b ∧ _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Satake ι X (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.aut K (.id ℚ) ι X) ∧
      ∃ R : Spectrum (Fin n × Fin n),
        R.M.AtomLaw R.U b ∧
        (∃ A : Device R → Prop, CompleteLayers A ∧ Book A ((m : ℝ) / n)) ∧
        ∃ (q : K →ₜ* R.G) (T : R.G → Matrix (Fin n) (Fin n) ℂ),
          (∀ g, R.U g = blowUp n (T g⁻¹)) ∧ Channel ι X q T R.M

end SR

end OAI.NumberTheory.Langlands.BlochKato
