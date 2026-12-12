import OAI.CategoryTheory.BigradedDG.OppositeActions
import OAI.Geometry.ExoticSphere.Sweep.ProductSlices
import OAI.Geometry.ExoticSphere.Sweep.TorusTrace

/-!
Forget the lift on the torus to compare the action of the lifted coefficients with the ordinary ring
sweep.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
namespace Sweep.Graph.PosedTrace
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  _root_.CategoryTheory Category
open Skein.EnhancedSewing Skein.PhasedTangle Skein.SpatialAlgebra
  OAI.CategoryTheory.BigradedDG.MarkedRepresentation Skein.Cylinder Skein.SweepTrace FramedRing
  Skein.TangleCategory

/-! End transport along a strict dg functor. -/

section
variable {A B C : DGCat} {i : A.Obj} {j : B.Obj} {k : C.Obj}

abbrev inducedEndMap (f : A ⟶ B) (h : f.obj i = j) :
    Morita.CohomologyMap (A.bundled.underlying.homComplex i i)
      (B.bundled.underlying.homComplex j j) :=
  (Morita.castEnd (A := B.bundled.underlying) h).comp (Morita.CohomologyMap.ofMap (f.map i i))

lemma inducedEndMap_congr {f g : A ⟶ B} (e : f = g)
    (h : f.obj i = j) (h' : g.obj i = j) (x) :
    inducedEndMap f h x = inducedEndMap g h' x := by subst g; rfl

lemma inducedEndMap_comp (f : A ⟶ B) (g : B ⟶ C) (h : f.obj i = j) (h' : g.obj j = k) (x) :
    inducedEndMap (f ≫ g) ((congrArg g.obj h).trans h') x =
      inducedEndMap g h' (inducedEndMap f h x) := by
  subst j k
  exact DFunLike.congr_fun (mapH_comp _ _) _

end

variable {S : PhasePair} (R : S.Reflection)

lemma retie_erase (S : PhasePair) {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    {b c : Background h M}
    (e : b = c) :
    reindex (S.globalDiagram _) e ≫ S.forgetPhaseBackground c =
      S.forgetPhaseBackground b ≫ reindex (S.globalDiagram _) (congrArg Background.forget e) := by
  subst c
  exact (id_comp _).trans (comp_id _).symm

variable (p : MarkedTorus AnnularWords.models)

lemma down_sig :
    unphased (labelOperations.atQ p p).site = (edge p.points).signature :=
  congrArg Background.forget (label_signature p p).symm

def route :
    (labelOperations.cylinderCategory R.diskAction p p).toCategory ⟶
      (S.on (edge p.points).signature).toCategory :=
  MarkedRepresentation.enter R p p ≫ S.forgetPhaseBackground (label p p).signature

lemma route_unit : (route R p).obj (labelOperations.unit p) = throughWire p.points := by
  rw [Slice.unit_straight]
  apply DecoratedTangle.unphased_ext
  apply Skein.FramedFamily.tangle_ext
  exact (through_w (label p p).src).trans (through_w (edge p.points).src).symm

abbrev intoPort (S : PhasePair) :
    (S.places.C (labelOperations.atQ p p).site).toCategory ⟶
      (S.on (edge p.points).signature).toCategory :=
  enterBareFiber (S.globalDiagram .bare) _ ≫ reindex _ (down_sig p)

lemma route_eq :
    route R p = S.lower (labelOperations.atQ p p) ≫ intoPort p S := by
  unfold route MarkedRepresentation.enter intoPort
  erw [assoc, retie_erase]
  exact (assoc _ _ _).symm.trans (assoc _ _ _)

variable {R p} {v : R.GaugeDecomposition} {F : Skein.SweepTrace.Sweep S.places}
  {T : SweepSystem R.diskAction labelOperations AnnularWords.models}

private abbrev rawPort (S : PhasePair) {a b : BoundaryPoints tor.cylinder} (e : a = b) :=
  enterBareFiber (S.globalDiagram _) ⟨_, a⟩ ≫ reindex (S.globalDiagram _)
    (congrArg (unphasedBackground _) e)

private lemma raw_port (F : Skein.SweepTrace.Sweep S.places) {a b : BoundaryPoints tor.cylinder}
    (e : a = b) {x y}
    (h : (rawPort S e).obj x = y) (i : ℤ) :
    inducedEndMap (rawPort S e) h (F.torusTrace AnnularWords.models a x i).val =
      Morita.castEnd (A := S.on (unphasedBackground _ b)) (show unphasedDecoratedTangle _ y.tangle =
          y from DecoratedTangle.unphased_ext rfl)
        (F.torusTrace AnnularWords.models b y.tangle i).val := by
  subst b y
  have h : rawPort S (a := a) rfl = enterBareFiber _ _ := comp_id _
  refine (inducedEndMap_congr h rfl rfl _).trans ?_
  exact DFunLike.congr_fun mapH_id _

lemma route_pairedSeries (r : LiftsTorusTrace (R.reflectionData v) F T) (p) (i : ℤ) :
    Morita.castEnd (A := S.on (edge p.points).signature) (route_unit R p)
        (mapH ((route R p).map _ _) (T.mode p i)) =
      (pairedSeries F p.points i).val := by
  have em : inducedEndMap (S.lower (labelOperations.atQ p p)) rfl (T.mode p i) =
      (F.torusTrace AnnularWords.models _ (labelOperations.unit p).tangle i).val :=
    (Morita.toQuasiFunctor_cohomology (toFun (S.lower _)) _ _ _).symm.trans (r p i)
  have h := DGCat.obj_congr (route_eq R p).symm (labelOperations.unit p) |>.trans (route_unit R p)
  refine (inducedEndMap_congr (route_eq R p) (route_unit R p) h _).trans ?_
  refine (inducedEndMap_comp (S.lower (labelOperations.atQ p p)) (intoPort p S) rfl
    (show (intoPort p S).obj ((S.lower _).obj (labelOperations.unit p)) = throughWire p.points from h) _).trans ?_
  refine (congrArg _ em).trans ?_
  exact (raw_port F (ends_p p p) (x := (labelOperations.unit p).tangle)
      (y := throughWire p.points) h i).trans
    (pairedSeries_apply F p.points i).symm

lemma inducedEndMap_injective {A B : DGCat} (f : A ⟶ B) [IsIso f] {i j}
    (h : f.obj i = j) :
    Function.Injective (inducedEndMap f h) := by
  let h' := DGCat.inv_obj h
  refine Function.LeftInverse.injective (g := inducedEndMap (inv f) h') (fun x => ?_)
  refine (inducedEndMap_comp _ _ _ _ x).symm.trans ?_
  refine (inducedEndMap_congr (IsIso.hom_inv_id f) _ rfl _).trans ?_
  exact DFunLike.congr_fun mapH_id x

open Manifold.Gluing Set in
lemma strip_noncompactComponents (Y : Manifold.Collars.OrientedManifold 2) :
    NoCompactInteriorComponent Y.cylinder := by
  have : PreconnectedSpace Band := Subtype.preconnectedSpace isPreconnected_Ioo
  intro x h
  let proj := fun z : Y.cylinder.inside.X => z.2.val
  have im : proj '' connectedComponent x = Band := by
    let f : Band → Y.cylinder.inside.X := Prod.mk x.1
    have sub : range f ⊆ connectedComponent x :=
      (isPreconnected_range (show Continuous f from continuous_const.prodMk continuous_id)).subset_connectedComponent ⟨x.2, rfl⟩
    ext t
    exact ⟨by rintro ⟨y,-,rfl⟩; exact y.2.prop,
      fun ht => ⟨f ⟨t, ht⟩, sub ⟨_, rfl⟩, rfl⟩⟩
  have cl : IsClopen (Band : Set ℝ) :=
    ⟨by rw [← im]; exact (h.image continuous_snd.subtype_val).isClosed, isOpen_Ioo⟩
  have t1 := (cl.eq_univ ⟨0, (0 : Band).prop⟩).symm ▸ mem_univ (1 : ℝ)
  exact lt_irrefl _ t1.2

lemma route_inj (v : R.GaugeDecomposition) (p : MarkedTorus AnnularWords.models) {i j}
    (u : (route R p).obj i = j) :
    Function.Injective (inducedEndMap (route R p) u) := by
  let f := S.lower (labelOperations.atQ p p)
  let g := intoPort p S
  have h : g.obj (f.obj i) = j :=
    (DGCat.obj_congr (route_eq R p) i).symm.trans u
  have claim (x) :
      inducedEndMap (route R p) u x =
        inducedEndMap g h (((R.reflectionData v).drop _).mapCohomology (i := i) (i' := i) x) :=
    (inducedEndMap_congr (route_eq R p) u (show _ = j from h) x).trans
      ((inducedEndMap_comp f g rfl h x).trans (congrArg _ (Morita.toQuasiFunctor_cohomology (toFun f) _ _ _).symm))
  have : IsIso g := by unfold g intoPort; infer_instance
  intro x y e
  rw [claim, claim] at e
  exact (R.reflectionData v).inj (strip_noncompactComponents _) i i (inducedEndMap_injective g h e)

end Sweep.Graph.PosedTrace

end

end OAI.Geometry.ExoticSphere
