import OAI.CategoryTheory.DG.StrictSpan
import OAI.Geometry.ExoticSphere.Charge.VacuumReflection
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Reflected placements identify the binary coefficient action with the opposite product.
-/

/-! Opposite product and the involution. -/

open scoped OAI.CategoryTheory.BigradedDG.Morita
namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.DG _root_.CategoryTheory MonoidalCategory
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Functor.LaxMonoidal
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {X Y X' Y' : PointedCategory} {A B C D : CategoryTheory.BigradedDG.Morita.DGAlgebra}

lemma op_realizes {f : X.marked ⟶ Y.marked} {v : PointedFunctor X Y} (p : v.Presents f) :
    v.op.Presents (MarkedDG.opp.map f) :=
  ⟨p.preservesBasepoint, (PointedFunctor.op_marked f p.preservesBasepoint).symm.trans
      (congrArg PointedFunctor.op p.induces)⟩

private lemma corner_op (X : PointedCategory) : X.basepointInclusion.op = X.op.basepointInclusion :=
  PointedFunctor.op_strict (X := alg X.basepointEnd) (Y := X) (X.A.inclusionFunctor
      (fun _ => X.basepoint)) rfl

lemma cornerMap_op (v : PointedFunctor X Y) : v.op.onBasepointEnd = v.onBasepointEnd.opposite := by
  apply PointedFunctor.onBasepointEnd_eq
  rw [← corner_op, ← corner_op, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_mapsTo, ← PointedFunctor.op_compose,
      ← PointedFunctor.op_compose,
    PointedFunctor.onBasepointEnd_basepointInclusion]

def opTensorEquiv (X Y : PointedCategory) : PointedFunctor (X.op.tensor Y.op) (X.tensor Y).op :=
  .strict _ _ (μ DGCat.opp X.dgc Y.dgc) rfl

lemma realizes_opTensorEquiv (X Y : PointedCategory) :
    (opTensorEquiv X Y).Presents (μ MarkedDG.opp X.marked Y.marked) :=
  ⟨rfl, PointedFunctor.marked_strict ..⟩

lemma opTensorEquiv_natural (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    v.op.tensor w.op ≫ᵥ opTensorEquiv Y Y' = opTensorEquiv X X' ≫ᵥ (v.tensor w).op := by
  obtain ⟨f, p⟩ := PointedFunctor.Presents.exists_presents v
  obtain ⟨g, q⟩ := PointedFunctor.Presents.exists_presents w
  exact (((op_realizes p).tensor (op_realizes q)).compose (realizes_opTensorEquiv Y Y')).eq
    ((realizes_opTensorEquiv X X').compose (op_realizes (p.tensor q)))
    (μ_natural MarkedDG.opp f g)

/- Passing strict identity-on-one-entry-endomorphism-chain maps. -/
private lemma strict_cornerMap (X Y : PointedCategory) (f : X.dgc ⟶ Y.dgc)
    (h : f.obj X.basepoint = Y.basepoint)
    (g : X.basepointEnd ⟶ Y.basepointEnd)
    (m : HEq (g.map () ()) (f.map X.basepoint X.basepoint)) :
    (PointedFunctor.strict X Y f h).onBasepointEnd = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor g := by
  have corner (Z : PointedCategory) :
      Z.basepointInclusion = PointedFunctor.strict (alg Z.basepointEnd) Z (Z.A.inclusionFunctor _) rfl :=
    rfl
  apply PointedFunctor.onBasepointEnd_eq
  erw [corner, corner, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_ofFunctor, ← PointedFunctor.strict_comp,
      ← PointedFunctor.strict_comp]
  apply PointedFunctor.strict_congr
  rcases Y with ⟨y, j⟩
  change X.dgc ⟶ y.dgCategory at f
  change (f : X.dgc ⟶ y.dgCategory).obj X.basepoint = j at h
  subst j
  apply CategoryTheory.DGCat.DGFunctor.ext' (by rfl)
  rintro ⟨⟩ ⟨⟩
  exact m

private def endFunctor {I J : Type} {E : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {F : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    (m : CategoryTheory.BigradedDG.Morita.DGFunctor E F) (i : I) :
    E.endAlgebra i ⟶ F.endAlgebra (m.obj i) where
  obj _ := ()
  map _ _ := m.map i i
  map_comp _ _ := m.map_comp _ _
  map_unit _ := m.map_unit _

private lemma cornerMap_eq_strict {I J : Type} {E : CategoryTheory.BigradedDG.Morita.IndexedCategory
      I} {F : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    (m : CategoryTheory.BigradedDG.Morita.DGFunctor E F) (i : I) :
    ((CategoryTheory.BigradedDG.Morita.toQuasiFunctor m).endAt i).algebraClass =
      OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (endFunctor m i) :=
  rfl

private def opTensorFunctor (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    A.op ▪ B.op ⟶ (A ▪ B).op :=
  endFunctor (E := A.op ⊠ B.op) (F := (A ⊠ B).op) (μ DGCat.opp A.toCategory B.toCategory) ((), ())

def opTensorMap (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (A.op ▪ B.op) (A ▪ B).op :=
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (opTensorFunctor A B)

lemma cornerMap_opTensorEquiv (X Y : PointedCategory) :
    (opTensorEquiv X Y).onBasepointEnd = opTensorMap X.basepointEnd Y.basepointEnd :=
  strict_cornerMap (X.op.tensor Y.op) (X.tensor Y).op _ rfl _ (by rfl)

lemma opTensorMap_natural (f : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass A B)
    (g : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass C D) :
    f.opposite.tensor g.opposite ≫ₜ opTensorMap B D =
      opTensorMap A C ≫ₜ (f.tensor g).opposite := by
  have k :=
    congrArg PointedFunctor.onBasepointEnd (opTensorEquiv_natural f.asPointedFunctor
        g.asPointedFunctor)
  simp only [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_tensor,
      cornerMap_opTensorEquiv, cornerMap_op, PointedFunctor.onBasepointEnd_asPointedFunctor] at k
  exact k

private def firstFactor (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) : A ⟶ A ▪ B :=
  endFunctor (A.leftFactor B ()) ()

private def lastFactor (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) : B ⟶ A ▪ B :=
  endFunctor (A.rightFactor B ()) ()

private lemma includeLeft_eq_of_firstFactor (A B) :
    (CategoryTheory.BigradedDG.Morita.includeLeft A B).algebraClass = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (firstFactor A B) :=
  cornerMap_eq_strict (A.leftFactor B ()) ()

private lemma includeRight_eq_of_lastFactor (A B) :
    (CategoryTheory.BigradedDG.Morita.includeRight A B).algebraClass = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (lastFactor A B) :=
  cornerMap_eq_strict (A.rightFactor B ()) ()

lemma firstFactor_opTensorMap (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    (CategoryTheory.BigradedDG.Morita.includeLeft A.op B.op).algebraClass ≫ₜ opTensorMap A B =
      (CategoryTheory.BigradedDG.Morita.includeLeft A B).algebraClass.opposite := by
  rw [includeLeft_eq_of_firstFactor, includeLeft_eq_of_firstFactor, opTensorMap, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_ofFunctor]
  rfl

lemma lastFactor_opTensorMap (A B : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    (CategoryTheory.BigradedDG.Morita.includeRight A.op B.op).algebraClass ≫ₜ opTensorMap A B =
      (CategoryTheory.BigradedDG.Morita.includeRight A B).algebraClass.opposite := by
  rw [includeRight_eq_of_lastFactor, includeRight_eq_of_lastFactor, opTensorMap, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_ofFunctor]
  rfl

def doubleOp (A : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass A A.op.op :=
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (DGCat.oppSquare.hom.app A.toCategory)

lemma cornerMap_twice (X : PointedCategory) :
    X.doubleOpposite.onBasepointEnd = doubleOp X.basepointEnd :=
  strict_cornerMap X X.op.op _ rfl _ (by rfl)

lemma doubleOp_natural (f : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass A B) :
    doubleOp A ≫ₜ f.opposite.opposite = f ≫ₜ doubleOp B := by
  have k :=
    congrArg PointedFunctor.onBasepointEnd (PointedFunctor.op_doubleOpposite f.asPointedFunctor)
  simp only [PointedFunctor.onBasepointEnd_compose, cornerMap_op, cornerMap_twice,
      PointedFunctor.onBasepointEnd_asPointedFunctor] at k
  exact k

lemma doubleOp_h (x : A.cohomHom () ()) : (doubleOp A).onCohomology x = x := by
  rw [doubleOp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor_onCohomology]
  exact DFunLike.congr_fun (CategoryTheory.BigradedDG.Morita.CohomologyMap.ofMap_id _) x

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

/-! Binary placements and reflections. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open Manifold.Cutting

variable {M N K : Manifold.Collars.CollaredPiece 2} (R : PhasedCategories)

abbrev BinaryPlacement (M N K : Manifold.Collars.CollaredPiece 2) :=
  Skein.TangleCategory.SplitPlace M.inside N.inside K.inside

def negative (p : BinaryPlacement M N K) : BinaryPlacement M.neg N.neg K.neg :=
  ⟨p.l.neg, p.r.neg, p.disjointRanges⟩

def binaryMap (p : BinaryPlacement M N K) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (vacuumAlgebra R M ▪ vacuumAlgebra R N)
      (vacuumAlgebra R K) :=
  (binaryAction R .lifted M N K p).algebraClass

lemma binaryMap_eq_action (S : AlgebraAction R .lifted) (p : BinaryPlacement M N K) :
    binaryMap R p = S.mapAlgebra ((VacuumData.one R .lifted M).pair (.one R .lifted N))
      (.one R .lifted K)
      (.two _ _ _ p) :=
  (S.two M N K p).symm

def reflection (M : Manifold.Collars.CollaredPiece 2) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (vacuumAlgebra R M)
      (vacuumAlgebra R M.neg).op :=
  ((R.rev (nil .lifted M)).toEnd emptyTangle
    (show PhasedTangle (nil .lifted M.neg) from emptyTangle) rfl).algebraClass

attribute [local irreducible] binaryMap pushforward oppositeIdentification reflection

structure ReflectionLaws : Prop extends ReflectionNaturality R where
  reflection_iso (M : Manifold.Collars.CollaredPiece 2) : (reflection R M).IsIso
  reflection_comp (M : Manifold.Collars.CollaredPiece 2) : reflection R M ≫ₜ (oppositeIdentification R M).opposite = doubleOp _
  binary_compat {M N K : Manifold.Collars.CollaredPiece 2} (p : BinaryPlacement M N K) :
    binaryMap R p ≫ₜ reflection R K =
      (reflection R M).tensor (reflection R N) ≫ₜ
        opTensorMap _ _ ≫ₜ (binaryMap R (negative p)).opposite

variable {R}

lemma ReflectionLaws.unary_compat (o : ReflectionLaws R) (p : Embedding M N) :
    pushforward R p ≫ₜ reflection R N =
      reflection R M ≫ₜ (pushforward (A := M.neg) (B := N.neg) R p.neg).opposite := by
  apply (o.toReflectionNaturality.iso N).opposite_isIso.cancel_right
  rw [assoc, o.reflection_comp, assoc, ← opposite_comp, o.square, opposite_comp, ← assoc,
      o.reflection_comp,
    doubleOp_natural]

section wind
variable (M) (d : Orientation.Field M.body.inner.domain)

private abbrev reorientedPiece : Manifold.Collars.CollaredPiece 2 := ⟨_, { M.cell with orientation := d }⟩

private def orientationMap (e : M.cell.orientation.neg = d) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (vacuumAlgebra R M)
      (vacuumAlgebra R (reorientedPiece M d)).op :=
  let site := nil .lifted M
  let F := fun y =>
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.C site) (R.C (site.orient y)).op
      (PhasedTangle.orient y)
  ((Eq.mp (congrArg F e) (R.rev site)).toEnd emptyTangle
    (show PhasedTangle (nil .lifted (reorientedPiece M d)) from emptyTangle) rfl).algebraClass

private def negativeTo (e : M.cell.orientation.neg = d)
    (p : BinaryPlacement M N K) : BinaryPlacement (reorientedPiece M d) N.neg K.neg :=
  ⟨⟨p.l.f, by subst d; exact p.l.neg.preservesOrientation, p.l.inj⟩, p.r.neg, p.disjointRanges⟩

private lemma oriented_binary_compat (e : M.cell.orientation.neg = d) (o : ReflectionLaws R)
    (p : BinaryPlacement M N K) :
    binaryMap R p ≫ₜ reflection R K =
      (orientationMap (R := R) M d e).tensor (reflection R N) ≫ₜ opTensorMap _ _ ≫ₜ
        (binaryMap R (negativeTo M d e p)).opposite := by
  subst d
  have k : orientationMap (R := R) M _ rfl = reflection R M := by unfold reflection; rfl
  rw [k]
  exact o.binary_compat p

end wind

def complement (p : BinaryPlacement M.neg N K) : BinaryPlacement M N.neg K.neg :=
  negativeTo M.neg _ M.cell.orientation.neg_neg p

lemma ReflectionLaws.complementary (o : ReflectionLaws R) (p : BinaryPlacement M.neg N K) :
    binaryMap R p ≫ₜ reflection R K =
      (oppositeIdentification R M).tensor (reflection R N) ≫ₜ
        opTensorMap _ _ ≫ₜ (binaryMap R (complement p)).opposite := by
  unfold oppositeIdentification
  exact oriented_binary_compat M.neg _ M.cell.orientation.neg_neg o p

variable (R) {b : Manifold.Gluing.OpenManifold 2} {L T : Manifold.Collars.OrientedBody b}
  {Y : Manifold.Collars.OrientedManifold 3}
  (c : Gluing) (s : Manifold.Collars.OrientedCut Y L T)

/-- Exact pair of feet. -/
def opening : BinaryPlacement ⟨_, L⟩ ⟨_, T⟩ Y.withoutBoundary :=
  have k := c.embeddings_eq s (0 : PhasedPoints .lifted _)
  ⟨s.left, s.right, by
    change Disjoint (Set.range s.left.f) (Set.range s.right.f)
    rw [← k.1, ← k.2]
    exact (c.pair s _).underlying.disjointRanges⟩

private lemma uniform {p q : BinaryOp (nil .lifted M) (nil .lifted N) (nil .lifted K)}
    (hp : p.obj emptyTangle emptyTangle = emptyTangle) (hq : q.obj emptyTangle emptyTangle =
        emptyTangle)
    (h : p = q) :
    ((R.binaryOp p).toEnd (emptyTangle, emptyTangle) emptyTangle hp).algebraClass =
      ((R.binaryOp q).toEnd (emptyTangle, emptyTangle) emptyTangle hq).algebraClass := by
  subst q; rfl

lemma foot :
    (vacuumFoot c R s).algebraClass = binaryMap R (opening c s) := by
  unfold binaryMap
  let op := opening c s
  refine uniform R (M := ⟨_, L⟩) (N := ⟨_, T⟩) (K := Y.withoutBoundary) (c.glue_empty s .lifted)
    (R.emptyBoundaryOps.binary_empty .lifted _ _ _ op) ?_
  have k := c.embeddings_eq s (0 : PhasedPoints .lifted _)
  refine Skein.PhasedTangle.two_span ?_ ?_ emptyTangle emptyTangle ((c.glue_empty s .lifted).trans
      (R.emptyBoundaryOps.binary_empty .lifted _ _ _ op).symm)
  · rw [(R.emptyBoundaryOps.binary_supported ..).1]
    exact k.1
  · rw [(R.emptyBoundaryOps.binary_supported ..).2.1]
    exact k.2

variable {R} (S : AlgebraAction R .lifted)
include S

lemma right_foot :
    (lastFoot c R s).algebraClass = pushforward (A := ⟨_, T⟩) (B := Y.withoutBoundary) R
      s.right := by
  rw [lastFoot, ofMorphism_comp, foot, binaryMap_eq_action R S, pushforward_one S]
  erw [← S.inr (VacuumData.one R .lifted ⟨_, L⟩) (VacuumData.one R .lifted ⟨_, T⟩), ← S.seq]
  rfl

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere
