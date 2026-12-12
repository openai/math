import OAI.CategoryTheory.DG.DerivedBimodule.DerivedSquares
import OAI.CategoryTheory.DG.OrthogonalGenerators
import OAI.Geometry.ExoticSphere.EasternComparison.BasepointInsertion
import OAI.Geometry.ExoticSphere.EasternComparison.BoundaryActions
import OAI.Geometry.ExoticSphere.EasternComparison.MarkedGluing
import OAI.Geometry.ExoticSphere.Excision.BoundarySquares
import OAI.Geometry.ExoticSphere.Excision.OppositeSquares
import OAI.Geometry.Skein.SeamAction.Realization

/-!
Generation by the marked boundary objects lifts a comparison of regions to compatible gluing data
for the eastern transposition.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open OAI.CategoryTheory.DG Excision.ChamberSquare OAI.CategoryTheory.BigradedDG.Morita.Pointed
  _root_.CategoryTheory
open Category
open OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor hiding assoc

namespace InducedEndMap

variable {A : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
  {P Q S : Excision.ChamberSquare.PointedCategory} (v : PointedFunctor A (underlyingPointed S))

lemma mapBasepointEnd_run (x : DerivedHom A.basepointEnd (endAlgebra S))
    (h : v.onBasepointEnd = DerivedBimodule.quasiFunctorClass x) :
    A.basepointInclusion.kernel ≫ᶜ v.kernel = (pointedAlgebraMap x).kernel ≫ᶜ
      (underlyingPointed S).basepointInclusion.kernel := by
  rw [←kernel_compose, ←onBasepointEnd_basepointInclusion, h, kernel_compose]

lemma mapBasepointEnd_spot (f : P ⟶ Q) :
    (underlyingPointed P).basepointInclusion.kernel ≫ᶜ (underlyingPointedMap f).kernel =
      (pointedAlgebraMap (mapEnd f)).kernel ≫ᶜ (underlyingPointed Q).basepointInclusion.kernel :=
  mapBasepointEnd_run (underlyingPointedMap f) _ (algebraClass_endAlg _).symm

lemma mapBasepointEnd_compose (m : DerivedHom A.basepointEnd (endAlgebra P)) (f : P ⟶ S)
    (h : v.onBasepointEnd = DerivedBimodule.quasiFunctorClass (m ≫ mapEnd f)) :
    A.basepointInclusion.kernel ≫ᶜ v.kernel =
      (pointedAlgebraMap m).kernel ≫ᶜ (underlyingPointed P).basepointInclusion.kernel ≫ᶜ
        (underlyingPointedMap f).kernel := by
  rw [mapBasepointEnd_run v _ h, pointedAlgebraMap_comp, kernel_compose, KernelClass.assoc,
      mapBasepointEnd_spot]

lemma viaJoint (m : Ho.of A.basepointEnd ≅ Ho.of (endAlgebra Q))
    (g : P ⟶ Q) (b : Q ⟶ S)
    (h : v.onBasepointEnd = DerivedBimodule.quasiFunctorClass (m.hom ≫ mapEnd b)) :
    (pointedAlgebraMap (mapEnd g ≫ m.inv)).kernel ≫ᶜ A.basepointInclusion.kernel ≫ᶜ v.kernel =
      (underlyingPointed P).basepointInclusion.kernel ≫ᶜ (underlyingPointedMap (g ≫ b)).kernel := by
  erw [mapBasepointEnd_compose v _ _ h,
    ←KernelClass.assoc, ←kernel_compose, ←pointedAlgebraMap_comp,
    _root_.CategoryTheory.Category.assoc, m.inv_hom_id, comp_id,
    ←KernelClass.assoc, ←mapBasepointEnd_spot, KernelClass.assoc, underlyingPointedMap_comp, kernel_compose]

lemma viaEast (m : DerivedHom A.basepointEnd (endAlgebra Q))
    (g : P ⟶ Q) (b : Q ⟶ S) (i : DGCat.QuasiFullyFaithful g.right)
    (h : v.onBasepointEnd = DerivedBimodule.quasiFunctorClass (m ≫ mapEnd b)) :
    A.basepointInclusion.kernel ≫ᶜ v.kernel =
      (pointedAlgebraMap (m ≫ (certify i).inv)).kernel ≫ᶜ
        (underlyingPointed P).basepointInclusion.kernel ≫ᶜ (underlyingPointedMap
            (g ≫ b)).kernel := by
  apply mapBasepointEnd_compose
  rw [mapEnd_comp, _root_.CategoryTheory.Category.assoc, ←certify_hom i, Iso.inv_hom_id_assoc]
  exact h

private lemma transportFactorization {D : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {X : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (m : DerivedHom D (endAlgebra Q)) (n : DerivedMap Q P) (e : P ⟶ S)
      (z : KernelClass (underlyingPointed S) X) :
    (pointedAlgebraMap (m ≫ n ≫ mapEnd e)).kernel ≫ᶜ
      (underlyingPointed S).basepointInclusion.kernel ≫ᶜ z =
      (pointedAlgebraMap (m ≫ n)).kernel ≫ᶜ (underlyingPointed P).basepointInclusion.kernel ≫ᶜ
        (underlyingPointedMap e).kernel ≫ᶜ z := by
  erw [←_root_.CategoryTheory.Category.assoc, pointedAlgebraMap_comp _ (mapEnd e), kernel_compose,
    ←KernelClass.assoc (underlyingPointed P).basepointInclusion.kernel, mapBasepointEnd_spot]
  simp only [KernelClass.assoc]

lemma comp_basepoint_kernel {R : Excision.ChamberSquare.PointedCategory}
    {X : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (m : DerivedHom A.basepointEnd (endAlgebra Q)) (g : P ⟶ Q) (b : Q ⟶ S)
      (i : DGCat.QuasiFullyFaithful g.right)
    (h : v.onBasepointEnd = DerivedBimodule.quasiFunctorClass (m ≫ mapEnd b))
    (e : P ⟶ R) (u : KernelClass (underlyingPointed S) X) (z : KernelClass (underlyingPointed R) X)
    (c : (underlyingPointedMap (g ≫ b)).kernel ≫ᶜ u = (underlyingPointedMap e).kernel ≫ᶜ z) :
    (pointedAlgebraMap (m ≫ (certify i).inv ≫ mapEnd e)).kernel ≫ᶜ
      (underlyingPointed R).basepointInclusion.kernel ≫ᶜ z =
      A.basepointInclusion.kernel ≫ᶜ v.kernel ≫ᶜ u := by
  rw [transportFactorization, ←KernelClass.assoc A.basepointInclusion.kernel, viaEast v m g b i h]
  simp only [KernelClass.assoc, c]

end InducedEndMap
namespace ComparisonSquare
open InducedEndMap

variable {N : Type} {A : AlgebraDiagram N DGCat} {v : N} {ε : N → ℤ}
    {X W Y : PointedAction A v} {Z : MarkedPairing ε X Y}
    {p q : PointedSquare} {g : SquareMap p q}
    {a : q.T ⟶ Y.markedCategory} {b : q.Z ⟶ Z.pointedTarget}
    (s : ComparisonSquare Z g a b)

def onBasepoint : KernelClass (alg (endAlgebra p.Z)) s.restrictedPairing.targetPointed :=
  (underlyingPointed p.Z).basepointInclusion.kernel ≫ᶜ s.factoringKernel

lemma factorization {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (t : PointedFunctor D (underlyingPointed Y.markedCategory))
    (x : DerivedHom D.basepointEnd (endAlgebra q.T))
    (i : DGCat.QuasiFullyFaithful g.T.right)
    (h : t.onBasepointEnd = DerivedBimodule.quasiFunctorClass (x ≫ mapEnd a)) :
    (pointedAlgebraMap (x ≫ (certify i).inv ≫ mapEnd p.east)).kernel ≫ᶜ s.onBasepoint =
      D.basepointInclusion.kernel ≫ᶜ t.kernel ≫ᶜ s.actionKernel := by
  exact InducedEndMap.comp_basepoint_kernel t x g.T a i h p.east _ _ s.east_commutes

lemma reach {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
    (z : PointedFunctor D (underlyingPointed Z.pointedTarget))
    (y : Ho.of D.basepointEnd ≅ Ho.of (endAlgebra q.Z))
    (h : z.onBasepointEnd = DerivedBimodule.quasiFunctorClass (y.hom ≫ mapEnd b)) :
    (pointedAlgebraMap (mapEnd g.Z ≫ y.inv)).kernel ≫ᶜ D.basepointInclusion.kernel ≫ᶜ z.kernel =
      s.onBasepoint ≫ᶜ s.comparison.pointedMap.kernel := by
  rw [onBasepoint, KernelClass.assoc, s.target_commutes]
  exact viaJoint z y g.Z b h

open Skein.EnhancedSewing Decomposition AnnularWords Sweep Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def restrictedGluing
    {H : MarkedPairing ε X W} {G : MarkedPairing ε W Y} {R : PhasedCategories} {r : HeightSplitting}
    (fore : RestrictedAction H) (aft : RestrictedAction G)
    (m : PointedFunctor (pointedMatch R r) W.pointedCategory)
    (t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory)
    (z : PointedFunctor (negativeCategory R r) Z.targetPointed)
    (x : DerivedHom (slotAlgebra R r) (endAlgebra q.T))
    (y : Ho.of (negativeAlgebra R r) ≅ Ho.of (endAlgebra q.Z))
    (i : DGCat.QuasiFullyFaithful g.T.right)
    (center : m.IsMoritaEquivalence)
    (ahead : t.onBasepointEnd = DerivedBimodule.quasiFunctorClass (x ≫ mapEnd a))
    (outside : z.onBasepointEnd = DerivedBimodule.quasiFunctorClass (y.hom ≫ mapEnd b)) :
    RestrictedGluing (Z := Z) m t z H G (x ≫ (certify i).inv ≫ mapEnd p.east) (mapEnd g.Z ≫
        y.inv) where
  H' := fore.restrictedPairing
  G' := aft.restrictedPairing
  Z' := s.restrictedPairing
  host := fore.comparison
  guest := aft.comparison
  composite := s.comparison
  u := fore.actionKernel
  p := s.actionKernel
  realizesHost := fore.realizesKernel
  realizesComposite := s.realizesKernel
  liftsProjectors := fore.preservesProjectorLifts m center
  factoringKernel := s.onBasepoint
  factorization := s.factorization t x i ahead
  factors_through := s.reach z y outside

end ComparisonSquare
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Excision.ChamberSquare

abbrev MarkerGenerates (a : PointedCategory) :=
  a.right.bundled.Generates (fun _ : Unit => CategoryTheory.BigradedDG.Morita.DGAlgebra.marker a)

structure FullyFaithfulComparison {p q : PointedSquare} (g : SquareMap p q) : Prop where
  fullyFaithfulAlgebra : DGCat.QuasiFullyFaithful g.A.right
  fullyFaithfulEast : DGCat.QuasiFullyFaithful g.T.right
  fullyFaithfulWest : DGCat.QuasiFullyFaithful g.L.right
  biBC : p.BiBC
  generatesAlgebra : MarkerGenerates p.A

theorem MatchedPair.fullyFaithfulComparison [BarGluing.HasBarGluing] {d : SplitSeam.{0}}
    {p : d.Node} {F : DGDiagram d}
    (f : MatchedPair d p) (K : SegalReplacement p F) (hd : d.Closed) :
    FullyFaithfulComparison (f.comparison K) where
  fullyFaithfulAlgebra := K.fullyFaithfulAlgebra
  fullyFaithfulEast := K.east f.j
  fullyFaithfulWest := K.west f.i
  biBC := f.beckChevalley K hd
  generatesAlgebra := K.generatesAlgebra

theorem baseChangeSquare_beckChevalley [BarBaseChange] {p : PointedSquare}
    (d : p.BiBC) (gen : MarkerGenerates p.A) : DerivedBimodule.TwoSidedBaseChange
      p.algebraSquare.comm :=
  let u := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.north
  let v := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.west
  let x := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.east
  let y := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.south
  ⟨d.fst.orth_endAlgebra (fun _ : Unit => CategoryTheory.BigradedDG.Morita.DGAlgebra.marker p.A) gen
      (fun _ _ n => (n (Subsingleton.elim ..)).elim) () rfl u v x y
      (fun _ n => (n (Subsingleton.elim ..)).elim) p.algebraSquare.comm,
   d.snd.orth_endAlgebra (fun _ : Unit => CategoryTheory.BigradedDG.Morita.DGAlgebra.marker p.A) gen
      (fun _ _ n => (n (Subsingleton.elim ..)).elim) () rfl v u y x
      (fun _ n => (n (Subsingleton.elim ..)).elim) p.algebraSquare.comm.symm⟩

private lemma beckChevalley_pointedSquare
    [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra]
    {a t l z : CategoryTheory.BigradedDG.Morita.DGAlgebra} {e : AlgebraSquare a t l z}
    (h : DerivedBimodule.TwoSidedBaseChange e.comm) : DerivedBimodule.ArrowBaseChange
      (ho e.nullaryOp) :=
  (DerivedBimodule.arrowBaseChange_ho_iff e.nullaryOp).mpr h

theorem pointedSquare_beckChevalley [BarBaseChange]
    [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] {p : PointedSquare}
    (d : p.BiBC) (gen : MarkerGenerates p.A) :
    DerivedBimodule.ArrowBaseChange (ho p.algebraSquare.op.nullaryOp) := by
  have gop : MarkerGenerates p.op.A :=
    (DGCat.generates_opp _ (fun _ : Unit => CategoryTheory.BigradedDG.Morita.DGAlgebra.marker p.A)).mpr gen
  rw [← p.algebraSquare_op]
  exact @beckChevalley_pointedSquare _ _ _ _ _ p.op.algebraSquare
    (baseChangeSquare_beckChevalley d.rev gop)

namespace FullyFaithfulComparison

section
variable {p q : PointedSquare} (g : SquareMap p q)

def topMap : arrowDiagram p.algebraSquare.op.north ⟶ arrowDiagram q.algebraSquare.op.north :=
  ArrowDiagram.homMk _ _ ((CommSq.mk g.north).map
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg ⋙
        CategoryTheory.BigradedDG.Morita.DGAlgebra.opp)).w

def bottomMap : arrowDiagram p.algebraSquare.op.south ⟶ arrowDiagram q.algebraSquare.op.south :=
  ArrowDiagram.homMk _ _ ((CommSq.mk g.south).map
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg ⋙
        CategoryTheory.BigradedDG.Morita.DGAlgebra.opp)).w

lemma comm :
    p.algebraSquare.op.nullaryOp ≫ bottomMap g = topMap g ≫ q.algebraSquare.op.nullaryOp := by
  apply NatTrans.ext
  funext i
  fin_cases i
  · exact ((CommSq.mk g.west).map (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg ⋙
          CategoryTheory.BigradedDG.Morita.DGAlgebra.opp)).w
  · exact ((CommSq.mk g.east).map (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg ⋙
          CategoryTheory.BigradedDG.Morita.DGAlgebra.opp)).w

lemma gluingMapZ : hoEval 1 (ho (bottomMap g)) = DerivedHom.opp (mapEnd g.Z) :=
  (hoEval_ho (bottomMap g) (1 : Fin 2)).trans (DerivedHom.opp_ho
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map g.Z)).symm

variable {g} (h : FullyFaithfulComparison g)

include h

lemma top_weakEquivalence : WeakEq (topMap g) := by
  intro i
  fin_cases i
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.derives_opp
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we (f := g.A) h.fullyFaithfulAlgebra)
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.derives_opp
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we (f := g.T) h.fullyFaithfulEast)

abbrev topDerivedIso := h.top_weakEquivalence.isoHo

abbrev topIso : DerivedIso p.T q.T := certify (f := g.T) h.fullyFaithfulEast

lemma eastTopMap : hoEval 1 h.topDerivedIso.hom = DerivedHom.opp h.topIso.hom :=
  (hoEval_ho (topMap g) (1 : Fin 2)).trans (DerivedHom.opp_ho
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map g.T)).symm

lemma eastTopInverse : hoEval 1 h.topDerivedIso.inv = DerivedHom.opp h.topIso.inv := by
  rw [← cancel_epi (hoEval 1 h.topDerivedIso.hom), ← HoAction.comp, Iso.hom_inv_id, HoAction.id,
    eastTopMap, ← DerivedHom.opp_comp, Iso.hom_inv_id, DerivedHom.opp_id]
  rfl

lemma gluingMapL : IsIso (hoEval 0 (ho (bottomMap g))) := by
  have w : WeakEq ((bottomMap g).app 0) :=
    CategoryTheory.BigradedDG.Morita.DGAlgebra.derives_opp (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we (f := g.L) h.fullyFaithfulWest)
  rw [hoEval_ho]
  exact w.isIso

def topInverse :
    DerivedHom (arrowDiagram q.algebraSquare.op.north) (arrowDiagram p.algebraSquare.op.south) :=
  h.topDerivedIso.inv ≫ ho p.algebraSquare.op.nullaryOp

lemma comparisonTest_route : h.topInverse ≫ ho (bottomMap g) = ho q.algebraSquare.op.nullaryOp := by
  rw [topInverse, assoc, ← ho_comp, comm, ho_comp]
  exact Iso.inv_hom_id_assoc h.topDerivedIso _

lemma comparisonTest_beckChevalley [BarBaseChange]
    [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] :
    DerivedBimodule.ArrowBaseChange h.topInverse :=
  DerivedBimodule.ArrowBaseChange.comp (DerivedBimodule.ArrowBaseChange.iso _)
    (pointedSquare_beckChevalley h.biBC h.generatesAlgebra)

lemma comparisonTestT : hoEval 1 h.topInverse = DerivedHom.opp (h.topIso.inv ≫ mapEnd p.east) := by
  rw [topInverse, HoAction.comp, eastTopInverse, hoEval_ho, DerivedHom.opp_comp, mapEnd,
      DerivedHom.opp_ho]
  rfl

end

open Skein.SpatialAlgebra CollarSlots Skein.EnhancedSewing Decomposition
open Charge.ExteriorAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {S : PhasePair} (R : S.Reflection)
variable {p : PointedSquare} {r : HeightSplitting} (b : BoundarySquare S r)
variable {g : SquareMap p b.pointedSquare} (h : FullyFaithfulComparison g)

abbrev eastBoundaryMap : DerivedHom (slotAlgebra R.diskAction r) (endAlgebra p.Z) := by
  have z := b.labelT.hom ≫ h.topIso.inv ≫ mapEnd p.east
  exact z

abbrev negativeBoundaryMap (g : SquareMap p b.pointedSquare) :
    DerivedHom (endAlgebra p.Z) (negativeAlgebra R.diskAction r) := by
  have z := mapEnd g.Z ≫ b.labelZ.inv
  exact z

variable [BarBaseChange] [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra]

def pointed : BcFactorization (b.boundaryMap R) where
  intermediate := arrowDiagram p.algebraSquare.op.south
  fromSource := h.topInverse
  toTarget := ho (bottomMap g)
  route := h.comparisonTest_route
  iso := h.gluingMapL
  bc := h.comparisonTest_beckChevalley

lemma eastBoundary_eq :
    (h.pointed R b).fromSlotAlgebra = DerivedBimodule.quasiFunctorClass
      (DerivedHom.opp (h.eastBoundaryMap R b)) := by
  change (b.boundaryMap R).viaT ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 h.topInverse) = _
  rw [b.viaT R, h.comparisonTestT, ← DerivedBimodule.quasiFunctorClass_comp, ← DerivedHom.opp_comp]

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R.diskAction}

omit [BarBaseChange] [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] in
lemma inverse_boundary_eq (s : Detection.SewnEvaluation Q) :
    (b.boundaryMap R).isoZ.inv ≫ₜ (viewVac s r).algebraClass = DerivedBimodule.quasiFunctorClass
      (DerivedHom.opp b.labelZ.inv) := by
  apply (b.boundaryMap R).isoZ.cancel_left
  rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, (b.boundaryMap R).isoZ.left, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id_comp, b.viaZ R s,
    OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, ← DerivedBimodule.quasiFunctorClass_comp, ← DerivedHom.opp_comp, Iso.hom_inv_id, DerivedHom.opp_id,
    DerivedBimodule.quasiFunctorClass_id, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_id]

lemma negativeBoundary_eq (s : Detection.SewnEvaluation Q) :
    (h.pointed R b).toBoundary ≫ₜ (viewVac s r).algebraClass =
      DerivedBimodule.quasiFunctorClass (DerivedHom.opp (negativeBoundaryMap R b g)) := by
  change (DerivedBimodule.quasiFunctorClass (hoEval 1 (ho (bottomMap g))) ≫ₜ
      (b.boundaryMap R).isoZ.inv) ≫ₜ _ = _
  rw [OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, gluingMapZ, inverse_boundary_eq, ← DerivedBimodule.quasiFunctorClass_comp,
      ← DerivedHom.opp_comp]

open AnnularWords Sweep

variable {P : SeamDecomposition r} {a : BarDecomposition P} {c : CapDecomposition a}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R.diskAction e}
  {β : Width.PageLocalization s e σ}

def comparisonData (w : CompatibleFactorization β (h.eastBoundaryMap R b)
      (negativeBoundaryMap R b g)) :
    CapProjection β (b.boundaryMap R) :=
  w.comparisonData (h.pointed R b) rfl (h.eastBoundary_eq R b) (h.negativeBoundary_eq R b s)

end FullyFaithfulComparison
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberSquare
open Skein.EnhancedSewing Decomposition Skein.SeamAction Skein.Collar
open Skein.SpatialAlgebra
open _root_.CategoryTheory

variable {D : PhasePair}

structure RegionComparison (μ : D.Reflection)
    (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat) where
  realization : PathRepFunctor
  readerComparison : ActionAndDuality E realization
  regionData : ReflectionData μ E
  sameEvaluation : readerComparison.reflection = regionData.reflection

variable {μ : D.Reflection} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

namespace RegionComparison
section
variable (S : Cutting P Q)

abbrev boundarySlots : SplitSeam := S.splitDiagram .lifted

abbrev p : (boundarySlots S).Node := (0 : SurfacePoints .lifted Y)

abbrev west := ClosedExpression.vac (P.west (p S)) rfl

abbrev east := ClosedExpression.vac (Q.east (p S)) rfl

abbrev matchedPair : MatchedPair (boundarySlots S) (p S) :=
  ⟨(), (), trivial, west S, east S⟩

abbrev raw (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat) :
    DGDiagram (boundarySlots S) :=
  S.cutFamily.restrictedDiagram E

abbrev pointedSquare (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat) :=
  (matchedPair S).pointedSquare (raw S E)

end

variable {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat} (M : RegionComparison μ E)
  (S : Cutting P Q)

include M in
lemma generation : Generation (raw S E) (p S) :=
  BasepointKeys.generation S.cutFamily M.regionData.modelComparison _

include M in
lemma segalCofibrant : (raw S E).SegalCof :=
  S.cutFamily.restrictedDiagram_ready M.readerComparison.compatible

lemma at_grip :
    (matchedPair S).pairedMark (raw S E) = M.regionData.inputPair S (P.vacuum E) (Q.vacuum E) :=
  BasepointKeys.evalInsertPair_eq S.cutFamily (p S) (i := ()) (j := ())
    (M.regionData.west (P.vacuum E)) (Q.vacuum E)
    (matchedPair S).x (matchedPair S).y
    (Expression.Vacuum.unique
      (M.regionData.reversalData.west_vacuum (P.vacuum_empty E)) (ClosedExpression.vacuum_vac _ _)) rfl

open MonoidalCategory

lemma restrict_left :
    (raw S E).splitPartition (matchedPair S).pairContext =
      E.splitPartition (ContextPartition.first (P.west (p S)) ctx⟦Q.east (p S)⟧) :=
  (S.cutAction .lifted).rename.peel_pull E
    (.west () (p S)) (.east () (p S))

lemma split_eq :
    (M.readerComparison.dualityTransposition S).split.atVertex (p S) =
      (raw S E).splitPartition (matchedPair S).pairContext ≫
        (M.readerComparison.reflection.activePlacementPage P (p S) ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom := by
  rw [restrict_left S]
  exact M.readerComparison.splitFunctor ..

variable [HasTransposition]

abbrev realizationData := M.readerComparison.sewingAction M.regionData M.sameEvaluation

abbrev comparisonTest := spanTest M.realizationData S

abbrev gluedPairing := (M.comparisonTest S).pairing

def markedGluing :
    MarkedGluing M.readerComparison.cups (matchedPair S) (raw S E) positiveCount
      (pageAction E P) (pageAction E Q) where
  zero := positive_zero
  closed := trivial
  z := (S.vacuum E).label
  m := M.regionData.inputPair S (P.vacuum E) (Q.vacuum E)
  S := M.readerComparison.dualityTransposition S
  t := (M.readerComparison.good S).equivalenceData
  splits := (M.realizationData.vacuum S).split
  joins := (M.realizationData.vacuum S).join
  cup := rfl
  westOppMap := M.readerComparison.reflection.activePlacementPage P (p S)
  east := 𝟙 _
  morita := (DGCat.weakEq_morita _).mp (WeakEq.id _)
  split_formula := M.split_eq S
  mark := M.at_grip S

def gluedComparison :
    PointedFunctor (atObject (μ.diskAction.closedCategory .lifted S.whole) emptyTangle)
      (M.gluedPairing S).targetPointed :=
  chart M.regionData.modelComparison (S.vacuum E)

lemma realizes_comparison : (M.comparisonTest S).comparisonKernel = (M.gluedComparison S).kernel :=
  HasPureMark.eq
    ⟨⟨_, (M.regionData.modelComparison.phaseMorphism (S.wholeContext .lifted)).hom_pure
          (S.vacuum E)⟩, rfl, rfl⟩
    (chart_hasPureMark M.regionData.modelComparison (S.vacuum E)) (.refl _)

abbrev eastMap : (pointedSquare S E).T ⟶ (pageAction E Q).markedCategory :=
  (M.markedGluing S).eastMap

abbrev gluedMap : (pointedSquare S E).Z ⟶ (M.gluedPairing S).pointedTarget :=
  (M.markedGluing S).gluedMap

def comparisonSquare [BarGluing.HasBarGluing] [ProjectorLift.ProjectorLiftCriterion]
    (ff : ExtendsFullyFaithful M.realization)
    (K : SegalReplacement (p S) (raw S E)) (n : K.ConstantOnAlgebra) :
    ComparisonSquare (M.gluedPairing S) ((matchedPair S).comparison K) (M.eastMap S)
      (M.gluedMap S) :=
  ((M.markedGluing S).inducedAction (M.segalCofibrant S) (M.generation S) ff K n).comparisonSquare

section
omit [HasTransposition]

variable {F : GlobalDiagram PhaseMode.lifted} {a : BoundaryColor .lifted} (s : ComparisonSpan F E)

abbrev sourceMark (F : GlobalDiagram PhaseMode.lifted) (x : MarkedObject E a) : Excision.ChamberSquare.PointedCategory :=
  pointedCategory (phasedFiber F a.site).toCategory x.wire

abbrev targetMark (y : (E.obj ctx⟦a⟧).Obj) := pointedCategory _ y

abbrev changeMark {x : MarkedObject E a} {y : (E.obj ctx⟦a⟧).Obj} (e : y = x.label) :
    targetMark y ⟶ targetMark x.label :=
  Excision.ChamberSquare.pointedMap _ _ (𝟙 _) e

abbrev equivalence (x : MarkedObject E a) {y : (E.obj ctx⟦a⟧).Obj} (e : y = x.label) :
    DerivedIso (sourceMark (F := F) x) (targetMark y) :=
  s.extendedSpan x.closedExpression (𝟙 E) (WeakEq.id E) x.wire y x.wire_eq
    (x.label_eq.trans e.symm)

lemma chart_map (x : MarkedObject E a) {y : (E.obj ctx⟦a⟧).Obj} (e : y = x.label) :
    (chart s x).onBasepointEnd = DerivedBimodule.quasiFunctorClass ((equivalence s x e).hom ≫
        mapEnd (changeMark (x := x) e)) := by
  subst y
  change _ = DerivedBimodule.quasiFunctorClass ((equivalence s x rfl).hom ≫ mapEnd (𝟙 _))
  rw [mapEnd_id, Category.comp_id, equivalence, ComparisonSpan.extendedSpan_id]
  exact chart_mapBasepointEnd ..

end

include M in
lemma equivalencePointT :
    CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (pointedSquare S E).T = (Q.vacuum E).label :=
  (M.markedGluing S).east_pairObj

include M in
lemma equivalencePointZ :
    CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (pointedSquare S E).Z = (S.vacuum E).label :=
  (M.markedGluing S).joint_pairObj

def equivalenceT :
    DerivedIso (sourceMark (D.globalDiagram .lifted) (Q.vacuum E)) (pointedSquare S E).T :=
  equivalence M.regionData.modelComparison (Q.vacuum E) (M.equivalencePointT S)

def equivalenceZ :
    DerivedIso (sourceMark (D.globalDiagram .lifted) (S.vacuum E)) (pointedSquare S E).Z :=
  equivalence M.regionData.modelComparison (S.vacuum E) (M.equivalencePointZ S)

lemma endMapT :
    (SpanTest.map M.realizationData Q).onBasepointEnd =
      DerivedBimodule.quasiFunctorClass ((M.equivalenceT S).hom ≫ mapEnd (M.eastMap S)) :=
  chart_map M.regionData.modelComparison (Q.vacuum E) (M.equivalencePointT S)

lemma endMapZ :
    (M.gluedComparison S).onBasepointEnd =
      DerivedBimodule.quasiFunctorClass ((M.equivalenceZ S).hom ≫ mapEnd (M.gluedMap S)) :=
  chart_map M.regionData.modelComparison (S.vacuum E) (M.equivalencePointZ S)

end RegionComparison
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Decomposition Skein.EnhancedSewing Skein.Collar
  Skein.SeamAction Excision.ChamberSquare
open Skein.SpatialAlgebra

open Charge.ExteriorAction AnnularWords Sweep

namespace RegionComparison
open SpanComposition SpanComposition.Three

variable {D : PhasePair} {μ : D.Reflection} {r : HeightSplitting}
variable [HasTransposition]

section
variable {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat} (A : RegionComparison μ E)

def realizationDiagram (w : BoundaryCuts r.polygon) : BoundarySquare D r where
  pointedSquare := pointedSquare w.pair E
  labelT := A.equivalenceT w.pair
  labelZ := A.equivalenceZ w.pair

def compositeFunctor (w : BoundaryCuts r.polygon) :
    PointedFunctor (negativeCategory μ.diskAction r) (compositePairing A.realizationData
        w).targetPointed :=
  A.gluedComparison w.pair

lemma comparisonZ (w : BoundaryCuts r.polygon) :
    RealizesKernel A.realizationData w (A.compositeFunctor w) :=
  A.realizes_comparison w.pair

variable [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]

section
variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)

def segalReplacement : SegalReplacement (p S) (raw S E) :=
  (SegalReplacement.exists_constantReplacement (p S) (A.segalCofibrant S).1).choose

omit [HasTransposition] in
lemma constantOnAlgebra : (A.segalReplacement S).ConstantOnAlgebra :=
  (SegalReplacement.exists_constantReplacement (p S) (A.segalCofibrant S).1).choose_spec

def seamComparison := (matchedPair S).comparison (A.segalReplacement S)

variable [BarGluing.HasBarGluing]

omit [HasTransposition] in
lemma fullyFaithfulComparison : FullyFaithfulComparison (A.seamComparison S) :=
  (matchedPair S).fullyFaithfulComparison (A.segalReplacement S) trivial

def comparisonOfExtension [ProjectorLift.ProjectorLiftCriterion]
    (ff : ExtendsFullyFaithful A.realization) :
    ComparisonSquare (A.gluedPairing S) (A.seamComparison S) (A.eastMap S) (A.gluedMap S) :=
  A.comparisonSquare S ff _ (A.constantOnAlgebra S)

end

variable [BarGluing.HasBarGluing] [ProjectorLift.ProjectorLiftCriterion]
variable (w : BoundaryCuts r.polygon)

def restrictedGluing (ff : ExtendsFullyFaithful A.realization) :
    RestrictedGluing (Z := compositePairing A.realizationData w)
      (m A.realizationData r)
      (t A.realizationData w)
      (A.compositeFunctor w)
      (leftPairing A.realizationData w)
      (rightPairing A.realizationData w)
      ((A.fullyFaithfulComparison w.pair).eastBoundaryMap μ (A.realizationDiagram w))
      (FullyFaithfulComparison.negativeBoundaryMap μ (A.realizationDiagram w)
          (A.seamComparison w.pair)) := by
  have z := (A.comparisonOfExtension w.pair ff).restrictedGluing (r := r) (R := μ.diskAction)
    (A.comparisonOfExtension w.pairL ff).toRestrictedAction
    (A.comparisonOfExtension w.pairR ff).toRestrictedAction
    (m A.realizationData r)
    (t A.realizationData w)
    (A.compositeFunctor w)
    (A.equivalenceT w.pair).hom
    (A.equivalenceZ w.pair)
    (A.fullyFaithfulComparison w.pair).fullyFaithfulEast
    (pagePointedEquivalence (A.realizationData).toReflectionData (mid r)).iso.morita
    (A.endMapT w.pair)
    (A.endMapZ w.pair)
  exact z

end

variable (C : SewingOperations μ) (A : RegionComparison μ (C.diagram .lifted))

variable {K : Skein.BallOperations} {Q : FilmEvaluation K μ.diskAction}
  {P : SeamDecomposition r} {b : BarDecomposition P} {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows μ.diskAction e}
  (β : Width.PageLocalization s e σ)

local notation "boundaryCuts" => s.polygonGluing r

def gluingData (hs : s.sewing = C.sewing)
    (g : SewingAction μ (C.diagram .lifted)) (align : C.sewingAction .lifted = g)
    (z : PointedFunctor (negativeCategory μ.diskAction r) (compositePairing g boundaryCuts).targetPointed)
    (hz : RealizesKernel g boundaryCuts z) :
    GluingData (Z := compositePairing g boundaryCuts) β (m g r) (t g boundaryCuts) z (leftPairing g boundaryCuts)
      (rightPairing g boundaryCuts) := by
  subst g
  exact SpanComposition.east C β hs z hz

def comparisonData [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]
    [BarGluing.HasBarGluing] [ProjectorLift.ProjectorLiftCriterion]
    [BarBaseChange] [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra]
    (ff : ExtendsFullyFaithful A.realization)
    (align : C.sewingAction .lifted = A.realizationData)
    (hs : s.sewing = C.sewing) :
    CapProjection β ((A.realizationDiagram boundaryCuts).boundaryMap μ) :=
  (A.fullyFaithfulComparison (boundaryCuts).pair).comparisonData μ (A.realizationDiagram boundaryCuts)
    ((A.restrictedGluing boundaryCuts ff).compatibleFactorization (gluingData C β hs A.realizationData align _
          (A.comparisonZ boundaryCuts)))

end RegionComparison
end EasternComparison

end

end OAI.Geometry.ExoticSphere
