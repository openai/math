module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import Mathlib.NumberTheory.Height.NumberField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightFactsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K L : Type} [Field K] [Field L] [NumberField L] [Places L]

/-- The canonical height differs from projective height by a bounded term.
Here we can use any generating family of sections of a power of
the diagonal pullback. -/
theorem Biext.height_comparison {A B : GS K} [A.IsAV] [B.IsAV]
    (P : Biext A B) (i : K →+* L) (f : A ⟶ B) (m : ℕ)
    {ι : Type} [Fintype ι] (s : ι → ((P.diagonal f)^m).Section)
    (hs : LineBundle.Generated s) :
    ∃ C : ℝ, ∀ (x : A.pt i) (a : (((P.diagonal f)^m).fiber x).Frame),
      |m * P.height i x (f.app i x) - Height.logHeight (fun j => a.coord ((s j).app x))| ≤ C := by
  exact Biext.heightComparisonImpl P i f m s hs

theorem AV.height_comparison (A : AV K) (i : K →+* L)
    (f : A.Hom A.dual) (m : ℕ)
    {ι : Type} [Fintype ι] (s : ι → ((A.poincare.diagonal f)^m).Section)
    (hs : LineBundle.Generated s) :
    ∃ C : ℝ, ∀ (x : A.pt i) (a : (((A.poincare.diagonal f)^m).fiber x).Frame),
      |m * A.height i x (f.app i x) - Height.logHeight (fun j => a.coord ((s j).app x))| ≤ C :=
  A.poincare.height_comparison i f m s hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
