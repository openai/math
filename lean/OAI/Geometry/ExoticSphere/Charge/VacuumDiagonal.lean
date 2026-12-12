import OAI.Geometry.ExoticSphere.Charge.OppositeDiagonal
import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.VacuumGluing

/-!
The vacuum comparison gives the regular diagonal reflected on the first factor after joint
localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Skein.EnhancedSewing Decomposition OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
  ExteriorAction
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

section part
open OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor
variable {X Y Z : PointedCategory}

lemma pointedReverseDiagonal_corner (X : PointedCategory) :
    (reverseDiagonal X.basepointEnd).asMarkedClass =
      (X.op.tensor X).basepointInclusion.kernel ≫ᶜ (pointedReverseDiagonal X).kernelClass := by
  have e := (X.op.basepointInclusion.tensor X.basepointInclusion).onBasepointEnd_basepointInclusion
  erw [onBasepointEnd_tensor, onBasepointEnd_basepointInclusion_val,
      onBasepointEnd_basepointInclusion_val, tensor_id, asPointedFunctor_id,
    unit_compose, ← op_basepointInclusion] at e
  erw [asMarkedClass_reverseDiagonal, e, kernel_compose, KernelClass.assoc,
      ← pointedReverseDiagonal_ff _ X.fullyFaithful_basepointInclusion]
  rfl

lemma corner_l (X : PointedCategory) (p : Morita.PointedLeftModule X.A X.basepoint) :
    (Morita.atEndLeft p).toPointedAlgebraHom.asMarkedClass =
      X.basepointInclusion.kernel ≫ᶜ p.kernelClass :=
  (kernel_restrict (X.A.inclusionFunctor (fun _ => X.basepoint)) () p).symm

lemma corner_app (v : PointedFunctor X Y) (d : KernelClass Y atObjectUnit)
    (p : MarkedClass Y.basepointEnd Morita.scalarAlgebra)
    (h : p.asMarkedClass = Y.basepointInclusion.kernel ≫ᶜ d) :
    (v.onBasepointEnd.pointedClass ⋈ₘ p).asMarkedClass = X.basepointInclusion.kernel ≫ᶜ v.kernel ≫ᶜ
      d := by
  erw [MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_quasiFunctorClass, h,
      ← KernelClass.assoc, ← kernel_compose, onBasepointEnd_basepointInclusion,
    kernel_compose, KernelClass.assoc]

lemma firstAction_commutes (v : PointedFunctor (X.tensor Y) Z) (r : PointedFunctor X Y.op)
    (p : Morita.PointedLeftModule Z.A Z.basepoint)
    (h : (v.kernel ≫ᶜ p.kernelClass).split = r.kernel) :
    v.onBasepointEnd.pointedClass ⋈ₘ (Morita.atEndLeft p).toPointedAlgebraHom =
      (r.onBasepointEnd.tensor (id Y.basepointEnd)).pointedClass ⋈ₘ reverseDiagonal
        Y.basepointEnd := by
  apply MarkedClass.asMarkedClass_bij.injective
  erw [corner_app v _ _ (corner_l Z p), ← onBasepointEnd_unit, ← onBasepointEnd_tensor,
    corner_app (r.tensor _) _ _ (pointedReverseDiagonal_corner Y)]
  refine congrArg ((X.tensor Y).basepointInclusion.kernel ≫ᶜ ·)
    ((KernelClass.split_bijective (X := X) (Y := Y)).injective ?_)
  erw [h, kernel_tensor, KernelClass.split_mix, pointedReverseDiagonal_split,
      KernelClass.unit_compose, kernel_unit, KernelClass.transpose_unit,
    KernelClass.compose_unit]

end part

variable {W : Manifold.Collars.CompactPiece 3} {M : Manifold.Collars.CompactPiece 2}
  {K : Skein.BallOperations}
variable {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {c : Gluing} {s : Equator W M} {v : PrismParametrization s}
  {d : DoubleModule R c s .lifted}

private lemma stow
    {H : Morita.LeftModule (R.closedCategory .lifted W.toCollaredPiece.orientedBoundary)}
      (p : FillingEvaluation Q W H) (x : PhasedTangle (boundarySite .lifted W))
    (e : x = emptyTangle) (t : H.cohomology x ()) (k : p.emptyValue x e = t) :
    p.pointedModule = (Morita.PointedBimodule.mk H t (by subst t; subst x; exact p.vacuum_gr)).cast e rfl := by
  subst x
  subst t
  rfl

private lemma vacuum_point (a : PrismEvaluation Q v d) :
    a.emptyValue _ (c.glue_empty s _) =
      d.doubleMap (p := 0) emptyTangle emptyTangle ((R.C (endAt M.toCollaredPiece.cell 0)).one
          emptyTangle) :=
  a.identity

lemma point_eq (a : PrismEvaluation Q v d) :
    a.pointedModule = d.vacuumModule :=
  stow a.toFillingEvaluation _ (c.glue_empty s _) _ (vacuum_point a)

lemma joint_localization :
    (EnhancedSewing.Corner.glue R .lifted c s).onBasepointEnd = (vacuumFoot c R s).algebraClass :=
  PointedFunctor.onBasepointEnd_of (X := (EnhancedSewing.Corner.pieceCategory R .lifted
        M.toCollaredPiece.cell.neg).tensor (EnhancedSewing.Corner.pieceCategory R .lifted
        M.toCollaredPiece.cell))
    (Y := EnhancedSewing.Corner.ambientCategory R .lifted W.toCollaredPiece.orientedBoundary) _
      (c.glue_empty s _)

lemma reflect_localization :
    (EnhancedSewing.Corner.reflect R .lifted M.toCollaredPiece.cell).onBasepointEnd =
      (invVac R M.toCollaredPiece).algebraClass :=
  PointedFunctor.onBasepointEnd_pointedFunctor ..

lemma vacuum_firstAction (a : PrismEvaluation Q v d) :
    (vacuumFoot c R s).algebraClass.pointedClass ⋈ₘ
      (Morita.atEndLeft a.pointedModule).toPointedAlgebraHom =
      ((invVac R M.toCollaredPiece).algebraClass.tensor (.id _)).pointedClass ⋈ₘ reverseDiagonal
        (vacuumAlgebra R M.toCollaredPiece) := by
  have h :=
    firstAction_commutes (EnhancedSewing.Corner.glue R .lifted c s)
      (EnhancedSewing.Corner.reflect R .lifted M.toCollaredPiece.cell) d.vacuumModule
      (EnhancedSewing.Corner.split_vacuum d)
  erw [joint_localization, reflect_localization] at h
  erw [point_eq a]
  exact h

attribute [local irreducible] Morita.includeRight vacuumFoot invVac OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.pointedClass reverseDiagonal

lemma wall_top (a : PrismEvaluation Q v d) :
    (lastFoot c R s).algebraClass.pointedClass ⋈ₘ
      (Morita.atEndLeft a.pointedModule).toPointedAlgebraHom = regularClass
      (vacuumAlgebra R M.toCollaredPiece) := by
  erw [lastFoot, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.pointedClass_comp, MarkedClass.assoc, vacuum_firstAction a,
      ← MarkedClass.assoc,
    ← pointedClass_comp, last_tensor, id_comp, ← reverseDiagonal_positive]

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere
