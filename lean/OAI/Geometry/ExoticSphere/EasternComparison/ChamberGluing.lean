import OAI.CategoryTheory.BigradedDG.Morita.ForgettingActions
import OAI.CategoryTheory.BigradedDG.Morita.SplitKernels
import OAI.Geometry.ExoticSphere.Charge.TensorRetracts
import OAI.Geometry.ExoticSphere.EasternComparison.MarkedFactorization

/-!
The two chamber orientations give compatible gluing maps on basepoint endomorphism algebras.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Charge.ExteriorAction

variable {X Y W : PointedCategory}

lemma split_second (c : KernelClass (X.tensor Y) atObjectUnit) :
    ((PointedFunctor.snd X Y).kernel ≫ᶜ c).oppositeModule = X.basepointFunctor.kernel ≫ᶜ
      c.split := by
  induction c using KernelClass.ind with | pt p =>
  have hx : (PointedFunctor.snd X Y).kernel ≫ᶜ p.kernelClass =
      (p.restrict (X.A.rightFactor Y.A X.basepoint) (.id _) Y.basepoint ()).kernelClass :=
    PointedFunctor.kernel_restrict (X.A.rightFactor Y.A X.basepoint) Y.basepoint p
  have hy : X.basepointFunctor.kernel ≫ᶜ p.kernelClass.split =
      (p.split.restrict (X.A.scalar X.basepoint) (.id _) () Y.basepoint).kernelClass :=
    PointedFunctor.kernel_restrict (X.A.scalar X.basepoint) () p.split
  rw [hx, hy, ← KernelClass.oppositeModule_eq]
  apply KernelClass.eq_of
  exact Morita.PointedZigzag.ofQuasiIso (Morita.BimoduleMap.ofComponents
      (fun _ y => (p.bimodule.c (X.basepoint, y) ()).id)
    (by rintro ⟨⟩ ⟨⟩ j x y; rw [Morita.AlgebraBimodule.left_scalar, Morita.AlgebraBimodule.left_scalar]; rfl)
    (fun _ _ _ _ _ => rfl)) (fun _ _ => CochainMap.quasiIso_id _) (Morita.AlgebraBimodule.mapH_id_apply _ p.point)

/-- The positive slot of a split reading. -/
lemma east_read (u : PointedFunctor W X.op) (q : KernelClass Y X)
    (c : KernelClass (W.tensor Y) atObjectUnit) (read : c.split = u.kernel ≫ᶜ q.transpose) :
    (PointedFunctor.snd W Y).kernel ≫ᶜ c = q ≫ᶜ X.basepointEvaluation := by
  apply KernelClass.oppositeModule_bijective.1
  rw [KernelClass.face_compose q, KernelClass.oppositeModule_basepointEvaluation, split_second,
      read,
    ← KernelClass.assoc, ← PointedFunctor.kernel_compose, PointedFunctor.basepointFunctor_compose]

lemma basepointInclusion_kernel_comp {X Y : PointedCategory} {Y' : PointedCategory}
    (u : PointedFunctor X Y) (a : Morita.AlgebraMorphism X.basepointEnd Y.basepointEnd)
      (h : u.onBasepointEnd = a.algebraClass)
    (c : KernelClass Y Y') :
    X.basepointInclusion.kernel ≫ᶜ u.kernel ≫ᶜ c = a.pointedBimodule.kernelClass ≫ᶜ
      Y.basepointInclusion.kernel ≫ᶜ c := by
  rw [← KernelClass.assoc, ← PointedFunctor.kernel_compose, ← u.onBasepointEnd_basepointInclusion,
      h, Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism,
    PointedFunctor.kernel_compose, KernelClass.assoc]; rfl

/-! Restriction in both factors. -/

variable {A B C : Morita.DGAlgebra}

private lemma split_unsplit (p : Morita.PointedBimodule A B.op () ()) :
    KernelClass.split (X := alg A) (Y := alg B) p.unsplit.kernelClass = p.kernelClass :=
  (KernelClass.split_eq ..).symm.trans (KernelClass.eq_of p.equivSplitUnsplit).symm

private lemma split_comp_of_pair (r : Morita.AlgebraMorphism A C.op)
    (v : Morita.PointedBimodule B C () ())
    (p : KernelClass ((alg A).tensor (alg B)) atObjectUnit)
    (h : p.split = r.pointedBimodule.kernelClass ≫ᶜ v.kernelClass.transpose) :
    (restrictPair r v).kernelClass =
      ((alg A).tensor (alg B)).basepointInclusion.kernel ≫ᶜ p := by
  unfold restrictPair
  rw [← evaluationL]
  congr 1
  apply (KernelClass.split_bijective (X := alg A) (Y := alg B)).1
  rw [split_unsplit, h, KernelClass.comp_eq, KernelClass.transpose_eq]

lemma held_vac (u : PointedFunctor W X.op) (r : Morita.AlgebraMorphism W.basepointEnd
      X.basepointEnd.op)
    (ru : u.onBasepointEnd = r.algebraClass)
    (q : KernelClass Y X) (c : KernelClass (W.tensor Y) atObjectUnit)
    (read : c.split = u.kernel ≫ᶜ q.transpose) :
    (restrictPair r (Y.basepointInclusion.kernel ≫ᶜ q ≫ᶜ
          X.basepointInclusion.rightAdjoint).rep).kernelClass =
      (W.tensor Y).basepointInclusion.kernel ≫ᶜ c := by
  rw [← box_corner, PointedFunctor.kernel_compose, KernelClass.assoc]
  apply split_comp_of_pair
  rw [PointedFunctor.kernel_tensor, KernelClass.split_mix, read, KernelClass.assoc, basepointInclusion_kernel_comp u r ru,
    KernelClass.rep_eq, KernelClass.transpose_compose, KernelClass.transpose_compose, KernelClass.assoc, ←PointedFunctor.kernel_op, PointedFunctor.op_basepointInclusion]

open Skein.EnhancedSewing Decomposition AnnularWords Sweep

abbrev chamberCategory (R : PhasedCategories) (M : Manifold.Collars.CollaredPiece 2) :=
  atObject (R.emptyBoundaryCategory .lifted M) emptyTangle

section leg
variable {b : Manifold.Gluing.OpenManifold 2} {L N : Manifold.Collars.OrientedBody b}
  {U : Manifold.Collars.OrientedManifold 3}
variable (c : Gluing) (R : PhasedCategories) (s : Manifold.Collars.OrientedCut U L N)

def chamberGluing :
    PointedFunctor ((chamberCategory R ⟨_, L⟩).tensor (chamberCategory R ⟨_, N⟩))
      (chamberCategory R U.withoutBoundary) :=
  .of _ _ (c.gluingFunctor R s (0 : PhasedPoints .lifted _)) (c.glue_empty s .lifted)

lemma chamberGluing_mapBasepointEnd :
    (chamberGluing c R s).onBasepointEnd = (vacuumFoot c R s).algebraClass :=
  PointedFunctor.onBasepointEnd_of ..

lemma chamberGluing_vac (p : Morita.PointedLeftModule (R.closedCategory .lifted U) emptyTangle) :
    ((chamberCategory R ⟨_, L⟩).tensor (chamberCategory R ⟨_, N⟩)).basepointInclusion.kernel ≫ᶜ
      (chamberGluing c R s).kernel ≫ᶜ p.kernelClass =
    (vacuumFoot c R s).pointedBimodule.kernelClass ≫ᶜ (Morita.atEndLeft p).kernelClass := by
  rw [basepointInclusion_kernel_comp _ _ (chamberGluing_mapBasepointEnd ..), ← evaluationL]

abbrev rightGluingMap :
    PointedFunctor (chamberCategory R ⟨_, N⟩) (chamberCategory R U.withoutBoundary) :=
  PointedFunctor.snd _ _ ≫ᵥ chamberGluing c R s

lemma rightGluingMap_mapBasepointEnd :
    (rightGluingMap c R s).onBasepointEnd = (lastFoot c R s).algebraClass := by
  rw [rightGluingMap, PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_snd,
      chamberGluing_mapBasepointEnd, lastFoot, Morita.AlgebraMorphismClass.ofMorphism_comp]

def reverseChamber (M : Manifold.Collars.CollaredPiece 2) :
    PointedFunctor (chamberCategory R M.neg) (chamberCategory R M).op :=
  .of _ _ (R.unrev (nil .lifted M)) rfl

lemma reverseChamber_mapBasepointEnd (M : Manifold.Collars.CollaredPiece 2) :
    (reverseChamber R M).onBasepointEnd = (invVac R M).algebraClass :=
  PointedFunctor.onBasepointEnd_of ..

end leg

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : BarDecomposition P}
  {c : CapDecomposition b}

variable {s : Detection.SewnEvaluation Q} {e : EastCharts c}

attribute [local irreducible] chamberGluing reverseChamber

lemma guest_reads (q : KernelClass (chamberCategory R (slotChamber r)) (pointedMatch R r))
    (read :
      ((chamberGluing s.sewing.gluing R (s.polygonGluing r).right).kernel ≫ᶜ
          (Charge.ExteriorAction.Cap s e).kernelClass).split =
        (reverseChamber R (matchChamber r)).kernel ≫ᶜ q.transpose) :
    (capView ((chamberCategory R (slotChamber r)).basepointInclusion.kernel ≫ᶜ q)).kernelClass =
      (capRead s e).kernelClass := by
  unfold capView
  rw [KernelClass.assoc]
  exact (held_vac _ _ (reverseChamber_mapBasepointEnd ..) q _ read).trans
    (chamberGluing_vac s.sewing.gluing R (s.polygonGluing r).right (Charge.ExteriorAction.Cap s e))

variable {σ : Width.PageRows R e} (β : Width.PageLocalization s e σ)

lemma host_reads {X : PointedCategory}
    (u : PointedFunctor (chamberCategory R (seamChamber r)) X.op)
      (q : KernelClass (pointedMatch R r) X)
    (read :
      ((chamberGluing s.sewing.gluing R (s.polygonGluing r).left).kernel ≫ᶜ
          (BarModule β).kernelClass).split =
        u.kernel ≫ᶜ q.transpose) :
    (pointedMatch R r).basepointInclusion.kernel ≫ᶜ q ≫ᶜ X.basepointEvaluation =
      (barModuleRead β).kernelClass := by
  rw [← east_read u q _ read, ← KernelClass.assoc (PointedFunctor.snd _ _).kernel,
      ← PointedFunctor.kernel_compose]
  rw [barModuleRead, KernelClass.comp_eq, barModuleEval, ← evaluationL]
  exact basepointInclusion_kernel_comp _ _ (rightGluingMap_mapBasepointEnd s.sewing.gluing R (s.polygonGluing r).left)
    (BarModule β).kernelClass

end EasternComparison

end

end OAI.Geometry.ExoticSphere
