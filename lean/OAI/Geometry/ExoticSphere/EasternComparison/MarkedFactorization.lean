import OAI.CategoryTheory.BigradedDG.Morita.OppositeAlgebras
import OAI.CategoryTheory.BigradedDG.Morita.OppositeKernels
import OAI.Geometry.ExoticSphere.Charge.CapProjection

/-!
Transport and restriction of a marked kernel give a compatible factorization on the western
boundary.
-/

/-! ## Marks on the east paste -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

section

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

/-- Convenient notation for reading a point at an equal index. -/
abbrev transportMark {i j : I} (H : Morita.PointedLeftModule A j) (e : i = j) :
    H.bimodule.cohomology i () :=
  e.symm ▸ H.point

lemma map_cast_mark {i j : I} (e : i = j)
    (H H' : Morita.PointedLeftModule A j) (f : Morita.DerivedMap H.bimodule H'.bimodule)
      (hf : f.cohomMap H.point = H'.point) :
    f.cohomMap (transportMark H e) = transportMark H' e := by subst i; exact hf

lemma evaluationL {i} (H : Morita.PointedLeftModule A i) :
    (atObject A i).basepointInclusion.kernel ≫ᶜ H.kernelClass = (Morita.atEndLeft H).kernelClass :=
  PointedFunctor.kernel_restrict (A.inclusionFunctor (fun _ : Unit => i)) () H

lemma evaluationR {i} (H : Morita.PointedRightModule A i) :
    H.kernelClass ≫ᶜ (atObject A i).basepointInclusion.rightAdjoint =
      (Morita.atEndRight H).kernelClass :=
  PointedFunctor.rightAdjoint_restrict (A.inclusionFunctor (fun _ : Unit => i)) () H

lemma face_corner {X Y : PointedCategory} (v : PointedFunctor X Y)
    (H : KernelClass Y atObjectUnit) :
    (v.kernel ≫ᶜ H).oppositeModule = H.oppositeModule ≫ᶜ v.op.rightAdjoint := by
  rw [KernelClass.face_compose, PointedFunctor.rightAdjoint_op]

lemma apex_corner_abs (X Y : PointedCategory) (v : PointedFunctor X Y.op)
    (H : KernelClass Y atObjectUnit) :
    (H.oppositeModule ≫ᶜ v.rightAdjoint) ≫ᶜ X.basepointInclusion.rightAdjoint =
      (Y.basepointInclusion.kernel ≫ᶜ H).oppositeModule ≫ᶜ
        v.onBasepointEnd.asPointedFunctor.rightAdjoint := by
  rw [KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose,
      ← v.onBasepointEnd_basepointInclusion, PointedFunctor.rightAdjoint_compose,
    face_corner, PointedFunctor.op_basepointInclusion, KernelClass.assoc]

variable {f : I → J} (v : Morita.OppositeAdjunction A B f) {i : I}

def liftEast (H : Morita.PointedLeftModule B (f i)) {M : Morita.LeftModule B}
    (u : Morita.DerivedMap H.bimodule M) :
    Morita.PointedLeftModule B (f i) :=
  ⟨M, u.cohomMap H.point, u.cohomMap.map_degree H.point_degree⟩

private lemma pointedRow_congr (P : Morita.RightModule A) {x y : P.cohomology () i} (e : x = y)
    (gx : Morita.Homogeneous 0 x) (gy : Morita.Homogeneous 0 y) :
    (Morita.PointedBimodule.mk P x gx : Morita.PointedRightModule A i) = Morita.PointedBimodule.mk P y gy := by subst x; rfl

lemma lift_apex (H : Morita.PointedLeftModule B (f i)) {M : Morita.LeftModule B}
    (u : Morita.DerivedMap H.bimodule M)
    (w : Morita.DerivedMap (v.pullRight H.bimodule) (v.pullRight M))
    (hw : w.cohomMap (v.pullClass _ H.point) = v.pullClass _ (u.cohomMap H.point)) :
    (Morita.PointedBimodule.mk (v.pullRight M) (w.cohomMap (v.pullPointedRight (i := i) H).point)
        (w.cohomMap.map_degree (v.pullPointedRight (i := i) H).point_degree) :
        Morita.PointedRightModule A i) =
      v.pullPointedRight (liftEast (f := f) (i := i) H u) := by
  exact pointedRow_congr (v.pullRight M) hw (w.cohomMap.map_degree
      (v.pullPointedRight (i := i) H).point_degree)
    (v.pullPointedRight (i := i) (liftEast (f := f) (i := i) H u)).point_degree

lemma apex (H : Morita.PointedLeftModule B (f i)) :
    (v.pullPointedRight (i := i) H).kernelClass = H.kernelClass.oppositeModule ≫ᶜ
      (v.functor.pointed i).rightAdjoint := by
  rw [PointedFunctor.rightAdjoint_pointedFunctor v.rightAdjoint, ← KernelClass.oppositeModule_eq,
      ← KernelClass.comp_eq]

lemma apex_corner (H : Morita.PointedLeftModule B (f i)) :
    (Morita.atEndRight (v.pullPointedRight (i := i) H)).kernelClass =
      (Morita.atEndLeft H).kernelClass.oppositeModule ≫ᶜ
        (v.functor.endAt i).algebraClass.asPointedFunctor.rightAdjoint := by
  rw [← evaluationR, apex, ← evaluationL, ← PointedFunctor.onBasepointEnd_pointedFunctor]
  exact apex_corner_abs (atObject A i) (atObject B (f i)) _ _

end

open Charge.ExteriorAction Skein.EnhancedSewing AnnularWords Decomposition Sweep

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : BarDecomposition P}
  {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R e}
  (β : Width.PageLocalization s e σ)

def westModule : Morita.PointedLeftModule (R.C r.negativeBoundary) emptyTangle :=
  ⟨(s.joinEast e β.page).paste, β.east.onLeft.cohomMap (s.eastLeftModule e).point,
    β.east.onLeft.cohomMap.map_degree (s.eastLeftModule e).point_degree⟩

lemma apex_westModule :
    β.easternModule = (s.reverseBoundary r).pullPointedRight (i := emptyTangle) (westModule β) := by
  exact lift_apex (s.reverseBoundary r) (i := emptyTangle) (s.eastLeftModule e) β.east.onLeft
    β.east.onRight (β.east.pullClass_commutes emptyTangle (s.eastLeftModule e).point)

lemma oppositeKernel_eq :
    (rightCapModule β).kernelClass = (Morita.atEndLeft (westModule β)).kernelClass.oppositeModule ≫ᶜ
      (viewVac s r).algebraClass.asPointedFunctor.rightAdjoint := by
  unfold rightCapModule
  rw [apex_westModule]
  exact apex_corner (s.reverseBoundary r) (i := emptyTangle) (westModule β)

lemma westModule_read :
    transportMark (westModule β) (s.sewing.gluing.glue_empty (s.polygonGluing r).outside .lifted) =
      (s.joinEast e β.page).pairing (p := 0) emptyTangle emptyTangle emptyTangle
        (transportMark (BarModule β) (s.sewing.gluing.glue_empty (s.polygonGluing r).left .lifted))
        (transportMark (Charge.ExteriorAction.Cap s e) (s.sewing.gluing.glue_empty
              (s.polygonGluing r).right .lifted)) := by
  erw [← map_cast_mark _ (s.eastLeftModule e) (westModule β) β.east.onLeft rfl,
    ← map_cast_mark _ (Charge.ExteriorAction.Bars s e) (BarModule β) β.change rfl, ← β.east.map_pairing]
  have h := (s.east e).empty
  rw [FillingEvaluation.vacant_is, FillingEvaluation.vacant_is, FillingEvaluation.vacant_is] at h
  exact congrArg β.east.onLeft.cohomMap h

/-! Reading a negative exterior action on the `BcFactorization`. -/

open OAI.CategoryTheory.DG _root_.CategoryTheory

section

variable {A B C : Morita.DGAlgebra}

abbrev pointedAlgebraMap (f : DerivedHom A B) : PointedFunctor (alg A) (alg B) :=
  (DerivedBimodule.quasiFunctorClass f).asPointedFunctor

lemma pointedAlgebraMap_ho (f : A ⟶ B) :
    pointedAlgebraMap (ho f) =
      PointedFunctor.strict _ _ (Morita.DGAlgebra.asCategory.map f) rfl := by
  unfold pointedAlgebraMap
  rw [DerivedBimodule.quasiFunctorClass_ho]
  exact Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism _

lemma pointedAlgebraMap_id (A : Morita.DGAlgebra) :
    pointedAlgebraMap (𝟙 (Ho.of A)) = PointedFunctor.unit _ :=
  (congrArg Morita.AlgebraMorphismClass.asPointedFunctor DerivedBimodule.quasiFunctorClass_id).trans
    (Morita.AlgebraMorphismClass.asPointedFunctor_id _)

lemma pointedAlgebraMap_comp (f : DerivedHom A B) (g : DerivedHom B C) :
    pointedAlgebraMap (f ≫ g) = pointedAlgebraMap f ≫ᵥ pointedAlgebraMap g :=
  (congrArg Morita.AlgebraMorphismClass.asPointedFunctor
      (DerivedBimodule.quasiFunctorClass_comp ..)).trans
    (Morita.AlgebraMorphismClass.asPointedFunctor_comp ..)

private lemma pointedAlgebraMap_op_ho (f : A ⟶ B) :
    (pointedAlgebraMap (ho f)).op = pointedAlgebraMap (DerivedHom.opp (ho f)) := by
  rw [DerivedHom.opp_ho, pointedAlgebraMap_ho, pointedAlgebraMap_ho, PointedFunctor.op_strict]
  rfl

lemma pointedAlgebraMap_op (f : DerivedHom A B) :
    (pointedAlgebraMap f).op = pointedAlgebraMap (DerivedHom.opp f) := by
  induction f using DerivedHom.induct with
  | arr g => exact pointedAlgebraMap_op_ho g
  | rev w =>
    rw [← PointedFunctor.compose_unit (pointedAlgebraMap _).op,
      ← pointedAlgebraMap_id, ← DerivedHom.opp_id, ← w.isoHo.hom_inv_id,
      DerivedHom.opp_comp, pointedAlgebraMap_comp, ← PointedFunctor.assoc, w.isoHo_hom,
      ← pointedAlgebraMap_op_ho, ← PointedFunctor.op_compose, ← pointedAlgebraMap_comp,
      ← w.isoHo_hom, w.isoHo.inv_hom_id, pointedAlgebraMap_id, PointedFunctor.op_unit, PointedFunctor.unit_compose]
  | comp g h a b => rw [DerivedHom.opp_comp,pointedAlgebraMap_comp,pointedAlgebraMap_comp,PointedFunctor.op_compose,a,b]

lemma pointedAlgebraMap_face (f : DerivedHom A B) (H : KernelClass (alg B) atObjectUnit) :
    ((pointedAlgebraMap f).kernel ≫ᶜ H).oppositeModule =
      H.oppositeModule ≫ᶜ (pointedAlgebraMap (DerivedHom.opp f)).rightAdjoint := by
  rw [face_corner, pointedAlgebraMap_op]

end

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

structure CompatibleFactorization (β : Width.PageLocalization s e σ) {A : Morita.DGAlgebra}
    (port : DerivedHom (slotAlgebra R r) A)
    (stand : DerivedHom A (negativeAlgebra R r)) where
  guest : KernelClass (alg (slotAlgebra R r)) (pointedMatch R r)
  host : KernelClass (pointedMatch R r) atObjectUnit
  match_guest : (capView guest).kernelClass = (capRead s e).kernelClass
  match_host : (pointedMatch R r).basepointInclusion.kernel ≫ᶜ host = (barModuleRead β).kernelClass
  project (k : KernelClass (pointedMatch R r) (pointedMatch R r)) (h : k.Projector) :
    ∃ z : KernelClass (alg A) atObjectUnit,
      (pointedAlgebraMap stand).kernel ≫ᶜ (Morita.atEndLeft (westModule β)).kernelClass ≪ᶜ z ∧
      (pointedAlgebraMap port).kernel ≫ᶜ z = guest ≫ᶜ k ≫ᶜ host

namespace CompatibleFactorization

variable {β}
variable {A : Morita.DGAlgebra} {port : DerivedHom (slotAlgebra R r) A}
  {stand : DerivedHom A (negativeAlgebra R r)}

lemma pageAction_eq (H : KernelClass (alg (slotAlgebra R r)) atObjectUnit) :
    oppositeRight H = H.oppositeModule := by
  rw [oppositeRight, KernelClass.oppositeModule_eq, KernelClass.rep_eq]

private lemma project_face (w : CompatibleFactorization β port stand)
    {B : Morita.DGAlgebra} (align : A.op = B)
    (board : Morita.AlgebraMorphismClass (slotAlgebra R r).op B) (alight :
        Morita.AlgebraMorphismClass B (positiveAlgebra R r))
    (hb : board = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : alight ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand))
    (k : KernelClass (pointedMatch R r) (pointedMatch R r)) (h : k.Projector) :
    ∃ intermediateKernel : KernelClass atObjectUnit (alg B),
      (rightCapModule β).kernelClass ≫ᶜ alight.asPointedFunctor.rightAdjoint ≪ᶜ intermediateKernel ∧
      intermediateKernel ≫ᶜ board.asPointedFunctor.rightAdjoint = oppositeRight (w.guest ≫ᶜ k ≫ᶜ w.host) := by
  subst B
  rw [oppositeKernel_eq, KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose,
      ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, ha, hb]
  obtain ⟨z, hc, ht⟩ := w.project k h
  refine ⟨z.oppositeModule, ?_, ?_⟩
  · have l := (KernelClass.oppositeModule_refines_iff _ _).mpr hc
    rw [pointedAlgebraMap_face] at l
    exact l
  · rw [pageAction_eq, ← ht]
    exact (pointedAlgebraMap_face _ _).symm

def comparisonData (w : CompatibleFactorization β port stand)
    {d : BoundaryMap R r} (p : BcFactorization d) (align : A.op = p.intermediateTarget)
    (hb : p.fromSlotAlgebra = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : p.toBoundary ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand)) :
    CapProjection β d :=
  ⟨p, w.guest, w.host, w.match_guest, w.match_host, w.project_face align _ _ hb ha⟩

end CompatibleFactorization
end EasternComparison

end

end OAI.Geometry.ExoticSphere
