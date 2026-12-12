import OAI.Geometry.ExoticSphere.Detection.TraceTransport
import OAI.Geometry.ExoticSphere.MatchedSweeps

/-!
The eastern base-change equivalence compares the pairing after localization with its restriction to
the original boundary category.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing Sweep Incidence AnnularWords

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
  (s : Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)
set_option genInjectivity false

variable (t : Detection.Traces (R.C r.positiveBoundary) emptyTangle)
  (k : Morita.PointedLeftModule (R.C r.positiveBoundary) emptyTangle)
variable {rail : CylinderOps}

abbrev Detection.SewnEvaluation.pairing :
    Detection.TracePairing (R.C r.positiveBoundary) emptyTangle :=
  ⟨t, s.eastModule e, k⟩

variable {s e} {σ : Width.PageRows R e} (β : Width.PageLocalization s e σ)

namespace Width.PageLocalization

abbrev localizedPairing : Detection.TracePairing (R.C r.positiveBoundary) emptyTangle :=
  ⟨t, β.easternModule, k⟩

variable {M : Models}

abbrev restrictedPairing (rail : CylinderOps) (w : Slot → TorusCollar M r.positiveBoundary) :
    Detection.TracePairing (ZeroWidthSubcategory R rail w) (emptyThinWire R rail w) :=
  (β.localizedPairing t k).restrict (underlyingWire _ w) (emptyThinWire R rail w)

variable {D : AnnularModel R rail} {H : TorusModel Q D} {T : SweepSystem R rail D.models}
variable {w : Slot → TorusCollar D.models r.positiveBoundary}

/-- Width-zero passage, all coefficient and category changes assembled, both marks. -/
def transport
    (sea : SweepLaws H T) (high : WidthBound T) (slide : SlidingLaw T)
      (ch : WidthReduction R rail w)
    (χ : MatchingOperators s T w) (broad : β.UniformWidthBound χ)
    (stone : PositiveModeVanishing) (strip : Morita.BarNilpotenceCriterion)
      (peel : Morita.RestrictionCalculus) :
    Detection.TraceTransport (s.pairing e t k) (β.restrictedPairing t k rail w) :=
  let back := peel.transport (underlyingWire _ w) (emptyThinWire R rail w) (β.localizedPairing t k)
    (clear sea high slide ch (β.width_bound χ broad stone strip))
  (Detection.TraceTransport.change β.pointedMap (Morita.PointedZigzag.refl k)).trans back

end Width.PageLocalization

end

end OAI.Geometry.ExoticSphere
