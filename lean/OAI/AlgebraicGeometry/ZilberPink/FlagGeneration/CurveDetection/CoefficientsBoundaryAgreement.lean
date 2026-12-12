module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MatchedFactors
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineBoundary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Specialization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticShift
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsAuxiliaryPunctures
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison

/-!
# Sides agree at boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

open Tangent Filter _root_.Topology

private lemma y_limit (A : EvaluationMaps D H) {p} (a : D.coast.Wave p) :
    Tendsto (fun t => LegendreFamily.gauge (A.yVal (a.lift t))) (𝓝[>] 0) (𝓝 1) := by
  apply gauge_limit
  have r : Tendsto (fun i => D.letIn.pt (D.out.total.H.loc (a.lift i))) (𝓝[>] 0)
      (𝓝 (D.origin.pt p)) := D.coast.wave_limit a
  have z := ((Sol.continuous_apply D.full.z).tendsto _).comp r
  rw [D.origin_pt] at z
  simp only [D.full.make_z,Function.comp_def,D.z_pt] at z
  simp only [A.yVal_val]
  simpa using! (z.const_add 1).pow 2

lemma CoefficientFactors.twins [Current] (C : CoefficientFactors A n N) {S : Hall} (j : Hom S P.H) :
    Nonempty (MatchedFactors D.edge (C.side false) (C.side true) j) := by
  change Nonempty (MatchedFactors D.coast.edge _ _ _)
  let L (i) : OrdinarySpecialization D.coast (LegendreFamily.line E).H :=
    ⟨A.side i,pass (A.sideOut i),rfl⟩
  have e : (L false).base = (L true).base := A.side_pair
  have matchLoc {p} (a : D.coast.Wave p) :
      (LegendreFamily.line E).H.loc ((L false).home a) = (LegendreFamily.line E).H.loc ((L true).home a) := by
    rw [← OrdinarySpecialization.home_loc,← OrdinarySpecialization.home_loc,e]
  have lim i {p} (a : D.coast.Wave p) :
      Tendsto (fun t => (C.side i).P (a.lift t)) (𝓝[>] 0) (𝓝 (C.bolt.P ((L i).home a))) := by
    have t := ((C.aux.good.cont.tendsto _).comp ((L i).limit a)).mul (y_limit A a)
    rw [mul_one] at t
    simp only [C.side_P]
    exact t
  refine ⟨{
    match_ := fun _ a => C.bolt.shift _ _ (matchLoc a)
    ar := ?_
    cmp := ?_
    turn := fun _ a =>
      ⟨(L false).inertia C.bolt.toArithmeticSystem a, (L true).inertia C.bolt.toArithmeticSystem a⟩ }⟩
  · intro s t a b r
    change (C.bolt.toArithmeticSystem.pull (L true).out).tr _ _ _ * _ =
      _ * (C.bolt.toArithmeticSystem.pull (L false).out).tr _ _ _
    rw [OrdinarySpecialization.up,OrdinarySpecialization.up]
    exact sending_shift _ _ _ e ..
  · intro s a
    have w := C.aux.good.P_eq _ _ (matchLoc a)
    have t := ((lim true a).inv.mul_const
      (GeneralLinearGroup.map (algebraMap ℚ ℂ) (C.bolt.shift _ _ (matchLoc a)))).mul (lim false a)
    rw [mul_assoc,← w,inv_mul_cancel] at t
    exact t
