import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
A chamber equivalence identifies the localized coefficient for the two evaluations of a matching.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Collar

variable {m : Models} {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}

def chamberProduct (R : PhasedCategories) (m : Models) :
    Skein.VacuumPlacement.VacuumData R .lifted :=
  (Skein.VacuumPlacement.VacuumData.ofFamily R .lifted (fun _ : Fin 9 => m.torus.cylinder)).pair
  (Skein.VacuumPlacement.VacuumData.ofFamily R .lifted (fun _ : Fin 2 => m.torus.cylinder))

lemma chamberProduct_vac :
    matchingAlgebra (vacuumEnd m R) = (chamberProduct R m).category.underlying.endAlgebra
      (chamberProduct R m).vac :=
  (chamberProduct R m).eq

/-- Match equivalence through placements. -/
structure ChamberEquivalence (R : PhasedCategories) (m : Models) (r : HeightSplitting) where
  obj : (chamberProduct R m).category → PhasedTangle (nil .lifted (matchChamber r))
  vacuum_eq : obj (chamberProduct R m).vac = emptyTangle
  chamber : Morita.QuasiFunctor (chamberProduct R m).category.underlying (R.emptyBoundaryCategory .lifted (matchChamber r)) obj
  fullyFaithful : chamber.FullyFaithful
  essentiallySurjective : ∀ y, ∃ x, (R.emptyBoundaryCategory .lifted (matchChamber r)).bundled.Isomorphic (obj x) y

def ChamberEquivalence.μ (d : ChamberEquivalence R m r) :
    Morita.AlgebraMorphism (matchingAlgebra (vacuumEnd m R)) (matchAlgebra R r) :=
  chamberProduct_vac.symm ▸ d.chamber.toEnd _ _ d.vacuum_eq

def pinEvaluation {H : Morita.PerfectHulls} {rail : CylinderOps}
    {pin : Morita.DegreeZeroClass (vacuumEnd m R) ()}
    (F : CollarData H rail pin P) : Morita.CohomologyEnd (vacuumEnd m R) () :=
  F.annular.slot.endEval emptyTangle (MvPolynomial.X ())

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} {s : Detection.SewnEvaluation Q}

def tLocalizedPairing (s : Detection.SewnEvaluation Q) (w : SlotEmbedding m P) (i : Slot)
    (a : (vacuumEnd m R).cohomHom () ()) :
    (capAlgebra R r).cohomHom () () :=
  (slotsToCap s r).mapCohomology (i := ()) (i' := ())
    ((w.τ R i).mapCohomology (i := ()) (i' := ()) a)

variable {b : BarDecomposition P} {c : CapDecomposition b} {e : EastCharts c}
  {σ : Width.PageRows R e}
variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()} {F : CollarData H rail pin P}

attribute [local irreducible] ChamberEquivalence.μ Morita.QuasiFunctor.compose capEval barModuleEval
  tLocalizedPairing invVac

structure MatchComparison (β : Width.PageLocalization s e σ) (w : SlotEmbedding m P)
    (h : HandleCoefficients F b) (u : CableCoefficient F)
      (p : MatchingAction F.annular.parameter) where
  meet : ChamberEquivalence R m r
  μNeg : Morita.AlgebraMorphism (matchingAlgebra (vacuumEnd m R)).op (vacuumAlgebra R (matchChamber r).neg)
  compat : ∃ d : Morita.RightAdjoint meet.μ,
    Nonempty (Morita.PointedEquivalence ((μNeg.compose (invVac R (matchChamber r))).pointedBimodule) d.pointedBimodule.op)
  compatible : DiagonalCompatibility (F.annular.slot.endMap emptyTangle) (pinEvaluation F)
    p (μNeg.compose (matchToCap s r)) (tLocalizedPairing s w) (capEval s e)
  localization : CommonLocalization (F.annular.slot.endMap emptyTangle) (pinEvaluation F)
    (pageCoefficient h u) (meet.μ.compose (matchToBar s r)) (barModuleEval β)

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere
