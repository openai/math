import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.LocalizeSplitDiagrams
import OAI.CategoryTheory.DG.PointedDiagrams

/-!
The pointed inclusion of algebra diagrams admits a retraction used to detect localizations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace Retract

def point (P : PointedDiagrams J) := P.universalPoint_exists.choose

def ε (P : PointedDiagrams J) : (withPoint J).obj (point P) ⟶ P :=
  P.universalPoint_exists.choose_spec.choose

theorem isUniversalPoint (P : PointedDiagrams J) : UniversalPoint (ε P) :=
  P.universalPoint_exists.choose_spec.choose_spec

theorem bijective (X : SplitDiagram J Morita.DGAlgebra) (P : PointedDiagrams J) :
    Function.Bijective (fun f : X ⟶ point P => (withPoint J).map f ≫ ε P) := by
  constructor
  · intro f g e
    exact (withPoint J).map_injective (((isUniversalPoint P).universal X _).unique e rfl)
  · intro g
    obtain ⟨k, hk⟩ := ((isUniversalPoint P).universal X g).exists
    obtain ⟨f, rfl⟩ := (withPoint J).map_surjective k
    exact ⟨f, hk⟩

def bij (X : SplitDiagram J Morita.DGAlgebra) (P : PointedDiagrams J) :
    ((withPoint J).obj X ⟶ P) ≃ (X ⟶ point P) :=
  (Equiv.ofBijective _ (bijective X P)).symm

theorem natural (X Y : SplitDiagram J Morita.DGAlgebra) (P : PointedDiagrams J)
    (f : X ⟶ Y) (g : (withPoint J).obj Y ⟶ P) :
    bij _ _ ((withPoint J).map f ≫ g) = f ≫ bij _ _ g := by
  obtain ⟨h, rfl⟩ := (bij Y P).symm.surjective g
  rw [Equiv.apply_symm_apply]
  apply (bij X P).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ ≫ (_ ≫ Retract.ε P) = (withPoint J).map (f ≫ h) ≫ _
  rw [(withPoint J).map_comp, assoc]

end Retract

def restrictPoint (J : Type) [SmallCategory J] [HasProjections J] :
    PointedDiagrams J ⥤ SplitDiagram J Morita.DGAlgebra :=
  Adjunction.rightAdjointOfEquiv Retract.bij Retract.natural

def unitDiagramAdj (J : Type) [SmallCategory J] [HasProjections J] :
    withPoint J ⊣ restrictPoint J :=
  Adjunction.adjunctionOfEquivRight Retract.bij Retract.natural

theorem universalPoint_counit (P : PointedDiagrams J) :
    UniversalPoint ((unitDiagramAdj J).counit.app P) := by
  change UniversalPoint ((withPoint J).map (𝟙 _) ≫ Retract.ε P)
  rw [(withPoint J).map_id, id_comp]
  exact Retract.isUniversalPoint P

theorem ff_counit (P : PointedDiagrams J) (x : J) :
    DGCat.QuasiFullyFaithful (((unitDiagramAdj J).counit.app P).right.app x) :=
  (universalPoint_counit P).preservesSlots x

theorem homotopical_withPoint : Homotopical (withPoint J) := by
  intro X Y f hf
  exact homotopical_asDgCat.splitDiagramPost J hf

theorem homotopical_restrictPoint : Homotopical (restrictPoint J) := by
  intro P Q f hf x
  have sq :=
    congrArg (fun k : (withPoint J).obj ((restrictPoint J).obj P) ⟶ Q => k.right.app x)
      ((unitDiagramAdj J).counit.naturality f)
  have h :
      DGCat.QuasiFullyFaithful (((withPoint J).map ((restrictPoint J).map f)).right.app x) := by
    refine DGCat.QuasiFullyFaithful.left ?_ (ff_counit Q x)
    change ((withPoint J).map ((restrictPoint J).map f)).right.app x ≫ _ =
      ((unitDiagramAdj J).counit.app P).right.app x ≫ f.right.app x at sq
    rw [sq]
    exact (ff_counit P x).comp ((DGCat.weakEq_morita _).mp
      (hf x)).1
  exact h () ()

def unitDiagramHomotopicalRetract (J : Type) [SmallCategory J] [HasProjections J] :
    HomotopicalRetract (withPoint J) where
  back := restrictPoint J
  forward := homotopical_withPoint
  backward := homotopical_restrictPoint
  unitIso := asIso (unitDiagramAdj J).unit

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {J : Type} [SmallCategory J] [HasProjections J]

/-- `Morita.DGAlgebra` `SplitDiagram` evaluation into derived DG categories. -/
def evalAlg (x : J) :
    HoAction (fun X : SplitDiagram J Morita.DGAlgebra => Morita.DGAlgebra.asCategory.obj
        (X.obj x)) :=
  (SplitDiagram.derivedEval x).trans homotopical_asDgCat.hoAction

theorem evalAlg_ho (x : J) {X Y : SplitDiagram J Morita.DGAlgebra} (f : X ⟶ Y) :
    evalAlg x (ho f) = ho (Morita.DGAlgebra.asCategory.map (f.app x)) := by
  simp [evalAlg, SplitDiagram.derivedEval_ho]

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

theorem detectsAlgebraLocalizations : DetectsDiagramLocalizations (evalAlg (J := J)) := by
  have e : evalAlg (J := J) = fun x => (unitDiagramHomotopicalRetract J).forward.hoAction.trans
      ((homotopical_under (unitDiagram J)).hoAction.trans (SplitDiagram.derivedEval x)) := by
    funext x
    apply HoAction.ext
    intros
    rw [evalAlg_ho, HoAction.trans_apply, HoAction.trans_apply, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply, Homotopical.map_ho, Homotopical.map_ho, SplitDiagram.derivedEval_ho]
    rfl
  rw [e]
  exact (unitDiagramHomotopicalRetract J).detectsDiagramLocalizations
    (detectsUnderLocalizations (unitDiagram J))

end DGLocalization

end

end OAI.CategoryTheory.DG
