import OAI.Geometry.ExoticSphere.Charge.ModuleLocalization
import OAI.Geometry.ExoticSphere.Charge.Reflections
import OAI.Geometry.ExoticSphere.Charge.VacuumDiagonal
import OAI.Geometry.Skein.VacuumPlacement.Categories

/-!
The two equatorial placements decompose the covering page into its handle and cable contributions.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

set_option maxHeartbeats 60000
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Decomposition
  Sweep ExteriorAction Diagonal

private lemma fractions_end {I : Type} {A : Morita.IndexedCategory I} {i : I}
    {P Q : Morita.PointedLeftModule A i} (p : Morita.PointedMap P Q)
    {U : Set (Morita.CohomologyEnd A i)}
    (h : Morita.FractionCriterion U (fun s x => s.val ▷ x) (fun s x => s.val ▷ x)
      (fun x : P.bimodule.cohomology i () => p.map.cohomMap x)) :
    Inverts (A := A.endAlgebra i) U (Morita.atEndLeft P).toPointedAlgebraHom
      (Morita.atEndLeft Q).toPointedAlgebraHom := by
  let u : Morita.PointedMap (Morita.atEndLeft P) (Morita.atEndLeft Q) :=
    p.restrict (A.inclusionFunctor (fun _ => i)) (.id _) () ()
  have e : (fun x => u.map.cohomMap (i := ()) (j := ()) x) =
      (fun x : P.bimodule.cohomology i () => p.map.cohomMap x) :=
    funext (p.onCohomology_restrict (A.inclusionFunctor (fun _ => i)) (.id _) () ())
  rw [inverts_iff]
  refine ⟨u, ?_⟩
  rw [LocalizedMap, e]
  exact h

private lemma fractions_corner {I J K : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {C : Morita.IndexedCategory K}
    (i : I) (j : J) (k : K) {P Q : Morita.PointedLeftModule C k} (p : Morita.PointedMap P Q)
    {f : I × J → K} (F : Morita.QuasiFunctor (A ⊠ B) C f) (vac : f (i, j) = k)
    {X : Type} (d : X → Morita.AlgebraCohomology (B.endAlgebra j)) {U : Set X}
    (l : Morita.AlgebraMorphism (B.endAlgebra j) ((A.endAlgebra i) ▪ (B.endAlgebra j)))
      (hl : l = Morita.includeRight _ _)
    (g : Morita.AlgebraMorphism ((A.endAlgebra i) ▪ (B.endAlgebra j)) (C.endAlgebra k))
    (hg : g = F.toEnd (i, j) k vac)
    (v : Morita.AlgebraMorphism (B.endAlgebra j) (C.endAlgebra k)) (hv : v = l.compose g)
    (h : let z := fun x => F.mapCohomology₂ (A.one i) (d x).val
         Morita.FractionCriterion U (fun x t => z x ▷ t) (fun x t => z x ▷ t)
          (fun t : P.bimodule.cohomology (f (i, j)) () => p.map.cohomMap t)) :
    Inverts (v.ring '' (d '' U)) (Morita.atEndLeft P).toPointedAlgebraHom
      (Morita.atEndLeft Q).toPointedAlgebraHom := by
  subst v
  subst l
  subst g
  subst k
  apply fractions_end p
  rw [Set.image_image]
  simp only [Morita.comp_algebraMap, Morita.includeRight_apply]
  exact {
    action_bijective := by rintro _ ⟨x,xu,rfl⟩; exact h.action_bijective x xu
    kernel_torsion := fun t t₀ =>
      let ⟨x, xu, g⟩ := h.kernel_torsion t t₀; ⟨_, ⟨x, xu, rfl⟩, g⟩
    clearsDenominators := fun t =>
      let ⟨x, xu, g⟩ := h.clearsDenominators t; ⟨_, ⟨x, xu, rfl⟩, g⟩
  }

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
  (s : Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)

abbrev vacuumClass := (Morita.atEndLeft (ExteriorAction.Bars s e)).toPointedAlgebraHom

def lastPageMap := (lastFoot s.sewing.gluing R e.barCharts.cut).algebraClass

variable {s e}

def denominators (σ : Width.PageRows R e) :
    Set (Morita.AlgebraCohomology (vacuumAlgebra R e.barCharts.page.toCollaredPiece)) :=
  (σ 0).data emptyTangle '' {x | Denominator x}

variable {σ : Width.PageRows R e} (β : Width.PageLocalization s e σ)

def vacuumMap : Morita.PointedMap (ExteriorAction.Bars s e) (BarModule β) := ⟨β.change, rfl⟩

attribute [local irreducible] Morita.includeRight vacuumFoot Morita.QuasiFunctor.toEnd
  Morita.QuasiFunctor.compose
lemma vacuum_fractions :
    Inverts ((lastPageMap s e).algebraMap '' denominators σ) (vacuumClass s e)
      (barModuleEval β).toPointedAlgebraHom := by
  rw [lastPageMap, Morita.AlgebraMorphismClass.ofMorphism_algebraMap]
  have h := fractions_corner (U := {x | Denominator x}) emptyTangle emptyTangle emptyTangle (vacuumMap β)
    (s.sewing.gluing.gluingFunctor R e.barCharts.cut (0 : PhasedPoints .lifted _)) (s.sewing.gluing.glue_empty e.barCharts.cut .lifted) ((σ 0).data emptyTangle)
    (Morita.includeRight (vacuumAlgebra R ⟨_, e.barCharts.page.toCollaredPiece.cell.neg⟩) (vacuumAlgebra R ⟨_, e.barCharts.page.toCollaredPiece.cell⟩)) rfl
    (vacuumFoot s.sewing.gluing R e.barCharts.cut) (by unfold vacuumFoot; rfl)
    (lastFoot s.sewing.gluing R e.barCharts.cut) rfl
    (β.localizesBar 0 emptyTangle emptyTangle)
  exact h

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000

open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
  OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
open Manifold.Cutting

variable {R : PhasedCategories} (δ : CategoryAction R .lifted)

private lemma read_assoc {X Y Z : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (p : A = X.basepointEnd) (q : B = Y.basepointEnd) (r : C = Z.basepointEnd) :
    Read.eval (Read.tensor_eq_basepointEnd (Read.tensor_eq_basepointEnd p q) r) (Read.tensor_eq_basepointEnd p (Read.tensor_eq_basepointEnd q r))
      (CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor.rassociate X Y Z) =
        associator A B C := by
  cases p; cases q; cases r
  exact associator_pointed ..

lemma action_assoc (A B C : Manifold.Collars.CollaredPiece 2) :
    δ.algebraAction.mapAlgebra
      (((VacuumData.one R .lifted A).pair (.one R .lifted B)).pair (.one R .lifted C))
      ((VacuumData.one R .lifted A).pair ((VacuumData.one R .lifted B).pair (.one R .lifted C)))
      (.assoc _ _ _) =
      associator (vacuumAlgebra R A) (vacuumAlgebra R B) (vacuumAlgebra R C) := by
  unfold CategoryAction.algebraAction; dsimp only
  rw [δ.assoc]
  exact read_assoc (VacuumData.one R .lifted A).eq (VacuumData.one R .lifted B).eq
    (VacuumData.one R .lifted C).eq

variable {L T : Manifold.Collars.CollaredPiece 2}

abbrev pairedPage (R : PhasedCategories) (A : Manifold.Collars.CollaredPiece 2) :=
  (VacuumData.one R .lifted A.neg).pair (.one R .lifted A)

abbrev pairedPageWithCable (R : PhasedCategories) (A T : Manifold.Collars.CollaredPiece 2) :=
  (pairedPage R A).pair (.one R .lifted T)

abbrev equatorialChambers (A T : Manifold.Collars.CollaredPiece 2) :=
  ((ChamberFamily.one A.neg).pair (.one A)).pair (.one T)

abbrev diagonalModule (R : PhasedCategories) (A : Manifold.Collars.CollaredPiece 2) :=
  twistedDiagonal (oppositeIdentification R A)

section

variable {P : Manifold.Collars.CollaredPiece 2}

structure SplitCover (L T P : Manifold.Collars.CollaredPiece 2) where
  placement : BinaryPlacement L T P
  cover : (Placement.two _ _ _ placement).Surjective

namespace SplitCover
variable (h : SplitCover L T P)

def leftInclusion : Embedding L P := h.placement.l

def negativeInclusion : Embedding L.neg P.neg := h.leftInclusion.neg

def pairedInclusion : Placement (equatorialChambers L T) ((ChamberFamily.one P.neg).pair (.one P)) :=
  (Placement.assoc _ _ _).seq ((Placement.one _ _ h.negativeInclusion).pair
      (.two _ _ _ h.placement))

variable (S : AlgebraAction R .lifted)
include S

lemma restrict_first :
    (CategoryTheory.BigradedDG.Morita.includeLeft _ _).algebraClass ≫ₜ Coefficients.binaryMap R
      h.placement = pushforward R h.leftInclusion := by
  erw [binaryMap_eq_action _ S, ← S.inl (.one R .lifted L) (.one R .lifted T), ← S.seq,
      pushforward_one S]
  rfl

lemma cover_iso : (Coefficients.binaryMap R h.placement).IsIso := by
  rw [binaryMap_eq_action _ S]; exact S.surjective _ _ _ h.cover

omit S

attribute [local irreducible] Coefficients.binaryMap pushforward
  CategoryTheory.BigradedDG.Morita.includeLeft CategoryTheory.BigradedDG.Morita.includeRight
  MarkedClass.compose

lemma restrict_paired_diagonal (o : ReflectionNaturality R) :
    (δ.algebraAction.mapAlgebra (pairedPageWithCable R L T) (pairedPage R P)
        h.pairedInclusion).pointedClass ⋈ₘ diagonalModule R P =
      externalProduct (diagonalModule R L) (regularClass (vacuumAlgebra R T)) := by
  suffices e :
      δ.algebraAction.mapAlgebra (pairedPageWithCable R L T) (pairedPage R P) h.pairedInclusion =
      regrouping (pushforward R h.negativeInclusion) (Coefficients.binaryMap R h.placement) by
    rw [e]
    apply regrouping_comp_diagonal
    · rw [restrict_first h δ.algebraAction]
      exact o.square h.leftInclusion
    · exact h.cover_iso δ.algebraAction
  erw [regrouping, ← action_assoc δ, binaryMap_eq_action _ δ.algebraAction,
      pushforward_one δ.algebraAction, ← δ.mapAlgebra_pair,
    ← δ.algebraAction.seq]
  rfl

end SplitCover
end

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} (s : Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} {e : EastCharts c}

abbrev openingPose (c : Gluing) {Y : Manifold.Collars.OrientedManifold 3}
    {d : Manifold.Gluing.OpenManifold 2} {A B : Manifold.Collars.OrientedBody d}
    (k : Manifold.Collars.OrientedCut Y A B) :=
  Placement.two _ _ _ (opening c k)

def SplitCover.composite (h : SplitCover L T e.barCharts.page.toCollaredPiece) (c₀ : Gluing) :
    Placement (equatorialChambers L T) (.one (barBoundary r)) :=
  h.pairedInclusion.seq (openingPose c₀ e.barCharts.cut)

def SplitCover.compositeAction (h : SplitCover L T e.barCharts.page.toCollaredPiece)
    (S : AlgebraAction R .lifted) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
      ((vacuumAlgebra R L.neg ▪ vacuumAlgebra R L) ▪ vacuumAlgebra R T) (barAlgebra R r) :=
  S.mapAlgebra (pairedPageWithCable R L T) (.one R .lifted (barBoundary r))
    (h.composite s.sewing.gluing)

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.includeRight
  CategoryTheory.BigradedDG.Morita.includeLeft pushforward Coefficients.binaryMap pointedClass
  MarkedClass.compose

private lemma restrict_vacuum (S : AlgebraAction R .lifted) :
    (S.mapAlgebra (pairedPage R e.barCharts.page.toCollaredPiece) (.one R .lifted (barBoundary r))
        (openingPose s.sewing.gluing e.barCharts.cut)).pointedClass ⋈ₘ vacuumClass s e =
      diagonalModule R e.barCharts.page.toCollaredPiece := by
  have h := vacuum_firstAction (s.bars e)
  rw [foot, binaryMap_eq_action _ S] at h
  exact h

lemma SplitCover.restrict_composite (h : SplitCover L T e.barCharts.page.toCollaredPiece)
    (o : ReflectionNaturality R) :
    (h.compositeAction s δ.algebraAction).pointedClass ⋈ₘ vacuumClass s e =
      externalProduct (diagonalModule R L) (regularClass (vacuumAlgebra R T)) := by
  erw [compositeAction, composite, δ.algebraAction.seq _
      (pairedPage R e.barCharts.page.toCollaredPiece), pointedClass_comp, MarkedClass.assoc,
    restrict_vacuum s δ.algebraAction]
  exact h.restrict_paired_diagonal δ o

lemma SplitCover.restrict_positive (h : SplitCover L T e.barCharts.page.toCollaredPiece)
    (S : AlgebraAction R .lifted) :
    (CategoryTheory.BigradedDG.Morita.includeRight _ _).algebraClass ≫ₜ
      (CategoryTheory.BigradedDG.Morita.includeLeft _ _).algebraClass ≫ₜ h.compositeAction s S =
      pushforward R h.leftInclusion ≫ₜ lastPageMap s e := by
  erw [lastPageMap, right_foot _ _ S, pushforward_one S, pushforward_one S, ← S.seq,
    ← S.inl (pairedPage R L) (.one R .lifted T), ← S.inr (.one R .lifted L.neg) (.one R .lifted L),
    compositeAction, ← S.seq, ← S.seq]
  rfl

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere
