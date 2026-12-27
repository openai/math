module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Filter
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Regrading a row
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category* D] [Abelian D]

/-- After any additive evaluation it suffices to check the standard cube. -/
lemma row_exact {a : Faces J}
    {K : CochainComplex C ℤ} {X : Subsets (J \ a.1) ⥤ C}
    (frame : (rc a d).Frame X K) (F : C ⥤ D) [F.Additive]
    {i : ℤ} (hi : i - d < J.card)
    (h : ∀ n : ℤ, n < (J \ a.1).card →
      ((cubeFr (J \ a.1)).cochain (X ⋙ F)).ExactAt n) :
    ((F.mapHomologicalComplex _).obj K).ExactAt i := by
  have hx := h (i-d-a.1.card) (by
    rw [Finset.card_sdiff_of_subset a.2.1]
    omega)
  rw [exactAt_iff_isZero_homology]
  apply hx.isZero_homology.of_iso
  -- as in Mix.AbelianImpl
  exact (homologyFunctor D _ i).mapIso
    ((frame.map F).comparison ≪≫ (rowChange J a d).cochainIso (X ⋙ F)) ≪≫
    ((homologyFunctor D (.up ℤ) 0).shiftIso (-a.1.card-d) i (i-d-a.1.card) (by omega)).app _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
