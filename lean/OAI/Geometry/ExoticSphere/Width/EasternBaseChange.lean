import OAI.Geometry.ExoticSphere.Detection.SewnEvaluation
import OAI.Geometry.ExoticSphere.SweepOperators

/-!
Localizing the bar region induces a comparison of the eastern modules before and after gluing the
cap.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open Decomposition Skein.EnhancedSewing Sweep Incidence AnnularWords

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
  (s : Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)
set_option genInjectivity false

structure Width.PageDenominators {I} (A : Morita.IndexedCategory I) where
  data (i) : CoefficientMap (Morita.CohomologyEnd A i)
  cubic (i) : SatisfiesFricke (data i)
  locallyNilpotent (x) (i j) : A.LocallyNilpotentCommutator (data i x).val (data j x).val
  ore : Morita.OreSystem (Set.image (fun x i => data i x) {p | Denominator p})

abbrev Width.PageRows (R : PhasedCategories) (e : EastCharts c) :=
  ∀ p : PhasedPoints .lifted e.barCharts.page.bd, Width.PageDenominators
    (R.C (endAt e.barCharts.page.toCollaredPiece.cell p))

namespace Detection.SewnEvaluation

abbrev barModule : Morita.LeftModule (R.C (boundarySite .lifted r.barPiece)) :=
  (s.bars e).pointedModule.bimodule

abbrev capModule : Morita.LeftModule (R.C (boundarySite .lifted r.capPiece)) :=
  (s.cap e).pointedModule.bimodule

abbrev polygonGluing (r : HeightSplitting) := s.gluing.boundaryCuts r.polygon

abbrev joinEast (h : Morita.LeftModule (R.C (boundarySite .lifted r.barPiece))) :=
  s.sewing.sewModules (s.polygonGluing r).toCutTriple h (s.capModule e)

end Detection.SewnEvaluation

def Width.LocalizesBar (σ : Width.PageRows R e) {h : Morita.LeftModule
      (R.C (boundarySite .lifted r.barPiece))}
    (change : Morita.DerivedMap (s.barModule e) h) : Prop :=
  ∀ p x y,
    let a := s.sewing.gluing.gluingFunctor R e.barCharts.cut p
    let out := s.sewing.gluing.join e.barCharts.cut p x y
    let z := fun q : PolynomialRing =>
      a.mapCohomology₂ ((R.C _).one x) ((σ p).data y q).val
    Morita.FractionCriterion {q | Denominator q}
      (fun q t => z q ▷ t)
      (fun q t => z q ▷ t)
      (fun t : (s.barModule e).cohomology out () => change.cohomMap t)

structure Width.EasternBaseChange (h : Morita.LeftModule (R.C (boundarySite .lifted r.barPiece)))
    (change : Morita.DerivedMap (s.barModule e) h) where
  onLeft : Morita.DerivedMap (s.joinEast e (s.barModule e)).paste (s.joinEast e h).paste
  map_pairing {p : PhasedPoints .lifted r.matchPiece.bd} (l n m x y) :
    onLeft.cohomMap ((s.joinEast e (s.barModule e)).pairing (p := p) l n m x y) =
      (s.joinEast e h).pairing l n m (change.cohomMap x) y
  onRight : Morita.DerivedMap ((s.reverseBoundary r).pullRight (s.joinEast e (s.barModule e)).paste)
    ((s.reverseBoundary r).pullRight (s.joinEast e h).paste)
  pullClass_commutes (x : PhasedTangle _)
    (t : (s.joinEast e (s.barModule e)).paste.cohomology (r.reorient x) ()) :
    onRight.cohomMap ((s.reverseBoundary r).pullClass _ t) = (s.reverseBoundary r).pullClass _ (onLeft.cohomMap t)

structure Width.PageLocalization (σ : Width.PageRows R e) where
  page : Morita.LeftModule (R.C (boundarySite .lifted r.barPiece))
  change : Morita.DerivedMap (s.barModule e) page
  localizesBar : Width.LocalizesBar s e σ change
  east : Width.EasternBaseChange s e page change

namespace Width.PageLocalization

variable {s e} {σ : PageRows R e} (β : PageLocalization s e σ)

abbrev rightModule := (s.reverseBoundary r).pullRight (s.joinEast e β.page).paste

def baseChangeMap : Morita.DerivedMap (s.eastModule e).bimodule β.rightModule :=
  β.east.onRight

def easternModule : Morita.PointedRightModule (R.C r.positiveBoundary) emptyTangle :=
  ⟨β.rightModule, β.baseChangeMap.cohomMap (s.eastModule e).point,
      β.baseChangeMap.cohomMap.map_degree (s.eastModule e).point_degree⟩

def pointedMap : Morita.PointedMap (s.eastModule e) β.easternModule :=
  ⟨β.baseChangeMap, rfl⟩

end Width.PageLocalization

end

end OAI.Geometry.ExoticSphere
