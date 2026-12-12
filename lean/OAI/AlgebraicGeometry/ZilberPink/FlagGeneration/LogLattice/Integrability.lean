module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvature
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessProofs

/-!
# Absolute integrability and pairing compatibility
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.Coeff.Sound
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems IteratedPeriods FieldDifferentials KaehlerDifferential Filter

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] {V : Coeff H n}

theorem flat (h : V.Sound) : ZeroCurvature ℚ H.A V.omega := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws.holds
  exact TensorFlatnessLaws.flat h.aux_fits.cont h.aux_fits

theorem dJ (h : V.Sound) :
    V.J.val.map (D ℚ H.A) = rightMulDifferentials V.omegaᵀ V.J.val + leftMulDifferentials V.J.val V.omega := by
  ext i j
  apply sub_eq_zero.mp
  apply Plot.detect
  intro g
  rw [map_sub, sub_eq_zero]
  refine congrArg (fun Z : Matrix n n ℂ => Z i j)
    (show (V.J.val.map (D ℚ H.A)).map g.hit =
      (rightMulDifferentials V.omegaᵀ V.J.val + leftMulDifferentials V.J.val V.omega).map g.hit from ?_)
  rw [Panel.map_add_forms, Panel.map_rmul, Panel.map_lmul, transpose_map]
  apply (smul_right_injective _ V.c.ne_zero)
  dsimp only
  rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.pol]
  have d : HasMatrixDerivAtZero (fun z => V.c.val • V.J.val.map (H.eval (g.pt z)))
      (V.c.val • (V.J.val.map (D ℚ H.A)).map g.hit) :=
    fun _ _ => (g.der _).const_smul V.c.val
  have p : HasMatrixDerivAtZero (fun z => (V.P (g.pt z)).val)
      ((V.P (g.pt 0)).val * V.omega.map g.hit) := h.fits g
  have t : HasMatrixDerivAtZero (fun z => (V.P (g.pt z)).valᵀ)
      (((V.P (g.pt 0)).val * V.omega.map g.hit)ᵀ) := fun _ _ => p _ _
  rw [d.unique ((t.mul_const V.B.Q).mul p)
    (Eventually.of_forall (fun _ => (h.pol _).symm)), transpose_mul]
  simp only [mul_assoc]

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  [FiniteDimensional ℚ E] [Finite ι] {P : Plain E ι} {Y : Coeff P.H n}

theorem flat_omega (h : Y.Sound) (i j : ι) (comm : Function.Commute (P.partialD i) (P.partialD j)) :
    (Y.omega.map (P.dx.coord j)).map (P.partialD i) +
      Y.omega.map (P.dx.coord i) * Y.omega.map (P.dx.coord j) =
    (Y.omega.map (P.dx.coord i)).map (P.partialD j) +
      Y.omega.map (P.dx.coord j) * Y.omega.map (P.dx.coord i) := by
  have e (a : ι) : P.dx.coord a = evaluateOnBaseDerivation (P.partialD a) :=
    LinearMap.ext_on_range (span_range_derivation ℚ P.A) fun _ ↦ by rw [evaluateOnBaseDerivation_D]; rfl
  rw [e i, e j]
  exact connectionMatrices_commute h.flat comm

theorem pair_omega (h : Y.Sound) (i : ι) :
    Y.J.val.map (P.partialD i) =
      (Y.omega.map (P.dx.coord i))ᵀ * Y.J.val + Y.J.val * Y.omega.map (P.dx.coord i) := by
  change (Y.J.val.map (D ℚ P.A)).map (P.dx.coord i) = _
  rw [h.dJ, Panel.map_add_forms, Panel.map_rmul, Panel.map_lmul]
  rfl
