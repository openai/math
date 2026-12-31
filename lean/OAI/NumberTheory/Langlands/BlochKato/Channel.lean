module

public import OAI.NumberTheory.Langlands.BlochKato.CentralLaw
public import OAI.NumberTheory.Langlands.ReelLive

/-!
# The marked channel of an arithmetic spectrum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands


open GlobalLanglandsGroup
open scoped Matrix

variable [LocalWDData]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {ℓ : ℕ} [Fact ℓ.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The marked matrix coefficient system T, with arithmetic spectral weight. -/
def Channel (ι : QpBar ℓ ≃+* ℂ) (X : FRep (QpBar ℓ) (AbsGal ℚ))
    (q : K →ₜ* G) {n : ℕ} (T : G → Matrix (Fin n) (Fin n) ℂ) (M : Age.Score G) : Prop :=
  ∃ Y : UDual G,
    Function.Surjective q ∧ Continuous T ∧
    (∀ g, (T g)ᴴ * T g = 1) ∧
    (∀ g h, T (g*h) = T g * T h) ∧
    (∀ g, Y.char g = (T g).trace) ∧
    (Y.toParam.comp q).asRat = (centralParam K (.id ℚ) ι X).dual ∧
    ∃ Z, M.Atoms Z ∧
      ((Z Y).real {0} = X.ordL ι ∅) ∧
      ((Z Y.dual).real {0} = X.ordL ι ∅) ∧
      ∀ A : UDual G, (A.dual.toParam.comp q).ratEuler.AtomSpectrum (Z A) A.poleNum

end OAI.NumberTheory.Langlands.BlochKato
