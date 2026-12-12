module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AnalyticSubgroups
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicGroup
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol

/-!
# Lie algebra as a plots model
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Analytic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Satin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Plots E] [IsHolModel E]

lemma model_sub (S : Submodule ℂ E) : IsHolModel S := by
  let := FiniteDimensional.complete ℂ E
  obtain ⟨p,ep⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have h {n} {g : Cn n → S} {z} {k} :
      PlotAt k g z ↔ ModelRegAt k g z := by
    rw [← regAt_cn,regAt_subtype,regAt_cn,plotAt_model]
    have lin {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
        [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℂ X] [NormedSpace ℂ Y]
        [FiniteDimensional ℂ Y] (u : X →L[ℂ] Y) (x) : ModelRegAt k u x := by
      have := FiniteDimensional.complete ℂ Y
      exact (show ModelRegAt .hol u x from u.analyticAt x).mono k.le_hol
    refine ⟨fun a => ?_,fun a => (lin S.subtypeL _).comp a⟩
    exact ((lin p.toContinuousLinearMap _).comp a).congr
      (.of_forall fun t => DFunLike.congr_fun ep (g t))
  exact { plotAt_hol := h, plotAt_smooth := h }

attribute [scoped instance] model_sub PurePeriod.matrixNormPlots

open scoped RealApproximation Matrix.Norms.Operator

variable {m n : Type} [Fintype m] [Fintype n]

open scoped AG PurePeriod in
private lemma lit_model : IsHolModel (Matrix m n ℂ) := inferInstance

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
scoped instance : IsHolModel (Matrix m n ℂ) := by
  exact lit_model

scoped instance lieModel [DecidableEq n] (S : LieSubalgebra ℂ (Matrix n n ℂ)) :
    IsHolModel S := model_sub S.toSubmodule

end Satin
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

lemma QGrp.hol_ex (G : QGrp) (X) : HolAt G.ex X := by
  have : IsHolModel G.lie := Satin.lieModel G.lie
  have := FiniteDimensional.complete ℂ G.Mat
  have h := holAt_of_analyticAt (G.analytic_ex X)
  exact QGrp.regAt_mat.mpr h
