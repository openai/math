import OAI.CategoryTheory.DG.LocalizeSplitDiagrams
import OAI.CategoryTheory.DG.ModuleLocalization
import OAI.CategoryTheory.DG.PointedDiagrams

/-!
Factoring a realization through the original objects gives a realization with unchanged object sets.
-/

/-! A realization preserving object sets. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J] {X Y : SplitDiagram J DG.DGCat}
    {S : ∀ x, Denominators (X.obj x)}

namespace ObjectFactorization

variable (f : X ⟶ Y)

abbrev middle : SplitDiagram J DGCat :=
  Y.relabel ((objects J).map f)

def left : X ⟶ middle f :=
  Y.relabelLift ((objects J).map f) f (𝟙 _) (id_comp _)

def right : middle f ⟶ Y :=
  Y.relabelMap ((objects J).map f)

theorem fac : left f ≫ right f = f :=
  SplitDiagram.relabelLift_map _ _ _ _

theorem bijective (x : J) : Function.Bijective ((left f).app x).obj :=
  Function.bijective_id

theorem weakEq_right {x : J} (h : DGCat.SplitGenerates (f.app x)) :
    WeakEq ((right f).app x) := by
  refine ⟨?_, h⟩
  intro a b
  exact CochainMap.quasiIso_id _

end ObjectFactorization

open ObjectFactorization

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable  [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

variable [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat)]

theorem AdmitsLoc.realize_bijective (h : X.AdmitsLoc S) :
    ∃ (Y : SplitDiagram J DG.DGCat) (f : X ⟶ Y),
      Y.Segal ∧ (∀ x, Function.Bijective (f.app x).obj) ∧
      ∀ x, Localizes (S x) (ho (f.app x)) := by
  obtain ⟨Y, f, _, hf⟩ := h.realize
  have hk (x) : Localizes (S x) (ho ((left f).app x)) := by
    have := (weakEq_right f (hf x).fills).isIso
    rw [← localizes_cancel_right _ (ho ((right f).app x)),
      ← ho_comp, ← comp_app, fac]
    exact hf x
  exact ⟨_, left f, h.segal hk, bijective f, hk⟩

end SplitDiagram

end

end OAI.CategoryTheory.DG
