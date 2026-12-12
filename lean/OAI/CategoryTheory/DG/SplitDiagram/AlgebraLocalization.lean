import OAI.CategoryTheory.DG.AlgebraLocalization
import OAI.CategoryTheory.DG.DGLocalization.PointedAlgebras
import OAI.CategoryTheory.DG.ModuleLocalization

/-!
Compatible localizations of algebra diagrams are realized by passing to pointed DG categories and
restricting back to the chosen objects.
-/

/-! Algebra `SplitDiagram` compatibility and passage to DG categories. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits DGLocalization
set_option backward.isDefEq.respectTransparency false

namespace SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {X Y : SplitDiagram J Morita.DGAlgebra} {S : ∀ x, AlgebraDenominators (X.obj x)}

theorem segal_viewed_iff : ((includeAlgebras J).obj X).Segal ↔ X.Segal := by
  refine ⟨fun h => ?_, fun h => h.post homotopical_asDgCat⟩
  intro x a b p q c
  rw [← weakEq_asDgCat, ← (WeakEq.iso (Morita.DGAlgebra.binary _ _).inv).left]
  exact h c

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem AdmitsAlgLoc.viewed (h : X.AdmitsAlgLoc S) :
    ((includeAlgebras J).obj X).AdmitsLoc S where
  blank := h.blank
  active hf := by
    obtain ⟨A, g, hg, i⟩ := h.active hf
    rw [invertsAlg_ho, Functor.map_comp] at i
    exact ⟨_, _, (localizesAlg_ho _).mp hg, i⟩
  split {x a b} _ _ c := by
    obtain ⟨A, B, f, g, hf, hg, l⟩ := h.split c
    refine ⟨_, _, _, _, (localizesAlg_ho _).mp hf, (localizesAlg_ho _).mp hg, ?_⟩
    have := (WeakEq.iso (Morita.DGAlgebra.binary A B).inv).isIso
    have k := ((localizesAlg_ho _).mp l).post (ho (Morita.DGAlgebra.binary A B).inv)
    rw [← ho_comp] at k
    exact k

theorem AdmitsAlgLoc.segal (h : X.AdmitsAlgLoc S)
    {f : X ⟶ Y} (hf : ∀ x, LocalizesAlg (S x) (ho (f.app x))) :
    Y.Segal :=
  segal_viewed_iff.mp
    (h.viewed.segal (f := (DGLocalization.includeAlgebras J).map f)
      (fun x => (localizesAlg_ho _).mp (hf x)))

end SplitDiagram

end

end OAI.CategoryTheory.DG

/-! Simultaneous interpolation of `Morita.DGAlgebra` `SplitDiagram` diagrams. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits DGLocalization
set_option backward.isDefEq.respectTransparency false

namespace SplitDiagram

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {X Y : SplitDiagram J Morita.DGAlgebra} {S : ∀ x, AlgebraDenominators (X.obj x)}

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

private theorem adjoint_loc {P : PointedDiagrams J}
    {a : (withPoint J).obj X ⟶ P} {x : J}
    (h : Localizes (S x) (ho (a.right.app x))) :
    LocalizesAlg (S x)
      (ho ((((unitDiagramAdj J).homEquiv _ _) a).app x)) := by
  let b := ((unitDiagramAdj J).homEquiv _ _) a
  let c := ((unitDiagramAdj J).counit.app P).right.app x
  have fac : Morita.DGAlgebra.asCategory.map (b.app x) ≫ c = a.right.app x := by
    have e : (withPoint J).map b ≫ (unitDiagramAdj J).counit.app P = a := by
      rw [← (unitDiagramAdj J).homEquiv_counit X P b]
      exact Equiv.symm_apply_apply _ _
    exact congrArg (fun k => k.right.app x) e
  have : WeakEq c :=
    ⟨ff_counit P x, DGCat.SplitGenerates.of_comp (fac ▸ h.fills)⟩
  have := this.isIso
  rw [localizesAlg_ho, ← localizes_cancel_right _ (ho c), ← ho_comp, fac]
  exact h

variable [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

variable [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat)]

private theorem pinned_vertex (h : X.AdmitsAlgLoc S) :
    ∃ (P : PointedDiagrams J) (a : (withPoint J).obj X ⟶ P),
      ∀ x, Localizes (S x) (ho (a.right.app x)) := by
  obtain ⟨Y, f, _, l⟩ := h.viewed.realize
  exact ⟨Under.mk (distinguishedPoint X ≫ f), Under.homMk f rfl, l⟩

theorem AdmitsAlgLoc.realize (h : X.AdmitsAlgLoc S) :
    ∃ (Y : SplitDiagram J Morita.DGAlgebra) (f : X ⟶ Y), ∀ x, LocalizesAlg (S x)
      (ho (f.app x)) := by
  obtain ⟨P, a, l⟩ := pinned_vertex h
  exact ⟨_, _, fun x => adjoint_loc (l x)⟩

variable {K : Type} [SmallCategory K]

/-- Simultaneous interpolation of an `Morita.DGAlgebra` `SplitDiagram` diagram. -/
theorem realize_diagram_alg {X : K ⥤ SplitDiagram J Morita.DGAlgebra}
    {S : ∀ k x, AlgebraDenominators ((X.obj k).obj x)}
    (adm : ∀ k, (X.obj k).AdmitsAlgLoc (S k))
    (maps : ∀ {k l} (u : k ⟶ l) x,
      MapsAlg (S k x) (S l x) (ho ((X.map u).app x))) :
    ∃ (Y : K ⥤ SplitDiagram J Morita.DGAlgebra) (f : X ⟶ Y),
      ∀ k x, LocalizesAlg (S k x) (ho ((f.app k).app x)) := by
  have st (x : J) :
      PreservesConnectedColimits (Under.forget (unitDiagram J) ⋙ evalSplitDiagram x) := by
    intro I _ _
    have := preservesConnectedColimits_evalSplitDiagram x I
    infer_instance
  obtain ⟨P, a, l⟩ :=
    (splitDiagramDetectingFamily.under (unitDiagram J)).existsDiagramLocalization (X := X ⋙ withPoint J) (S := S) st
      (fun k => pinned_vertex (adm k))
      (fun u x => (MapsAlg.ho_iff ((X.map u).app x)).mp (maps u x))
  refine ⟨P ⋙ restrictPoint J, {
    app := fun k => ((unitDiagramAdj J).homEquiv _ _) (a.app k)
    naturality := ?_
  }, fun k x => adjoint_loc (l k x)⟩
  intro k n u
  rw [← Adjunction.homEquiv_naturality_left,
    Functor.comp_map, ← Adjunction.homEquiv_naturality_right]
  exact congrArg ((unitDiagramAdj J).homEquiv _ _) (a.naturality u)

end SplitDiagram

end

end OAI.CategoryTheory.DG
