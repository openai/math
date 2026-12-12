module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Availability
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.CommonModel

/-!
# Assembling anchored raw recital; main reduction to finishers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {E sng k}
open Tangent Jacobi.Dyadic Period
open FlagGeneration.CurveDetection Coefficients

namespace Scene

variable (r : Scene E sng k) (b : OpenThickening r.D r.σ)

variable [HodgeRealization] [Current] [GrowthCriterion] (c : IntegralCoordinates sng.toScore) (t : Tune r c)

theorem atBank : AtProjection (r.panel c t) b.toCurveInduction (r.duet b) where
  inhabited := by have : Nonempty B.P.n := B.hp.stage.nonempty; infer_instance
  good := r.duet_good b
  wt := rfl
  rich := r.duet_rich b
  mild p hp z hz _ lim rat := r.mild b p hp lim z hz rat
  link _ _ e f g a op face d u one coord := by
    obtain ⟨l⟩ := b.l.toPort r.L.openPart e g.toHom one_pos f.toHom a op face d u one coord
    obtain ⟨j⟩ := b.r.toPort r.L.openPart e g.toHom two_pos f.toHom a op face d u one coord
    let tan : PairedLifts r b e f g := ⟨l,j⟩
    exact ⟨tan.link c t⟩

theorem anchored [InductionAvailable] : Anchor (r.recital c t).V := by
  obtain ⟨_,_,_,h⟩ := r.coord
  obtain ⟨b⟩ := h.brook r.D r.σ r.σt
  exact InductionAvailable.anchor _ _ _ r.i_mem (r.floor c t) _ _ _ (r.atBank b c t)

end Scene

theorem lab [HodgeRealization] [Current] [PureDescent] [GrowthCriterion] [InductionAvailable] [Finish]
    (Q : DegreeEstimates.Qualification) (gen : GenerationCriterion Q) (boundary : Boundary.Supply) :
    Atoms Q := by
  apply toAtoms boundary
  intro _ _ _ _ sng _ u
  obtain ⟨c⟩ := integralCoordinates sng.toScore
  obtain ⟨_,r,⟨t⟩⟩ := scene u c
  exact Finish.finish Q gen (r.recital c t) (r.anchored c t)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
