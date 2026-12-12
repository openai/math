module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
public import Mathlib.Analysis.Analytic.Polynomial

/-!
Coordinate criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  (P : Plain E ι)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

lemma analyticAt_eval {f : X → ι → ℂ} (h : ∀ i, AnalyticAt ℂ (f · i) x) :
    AnalyticAt ℂ (fun t => P.eval (f t)) x :=
  AnalyticAt.aeval_mvPolynomial h P.poly

variable [FiniteDimensional ℚ E] [Finite ι]

lemma analyticAt {f : X → P.H.Pt} (h : ∀ i, AnalyticAt ℂ (fun t => P.coord (f t) i) x)
    (a : P.A) : AnalyticAt ℂ (fun t => f t a) x := by
  induction a using P.induction with
  | base =>
    simp_rw [Sol.commutes]
    exact analyticAt_const
  | X i => exact h i
  | add _ _ ha hb => simp_rw [map_add]; exact ha.add hb
  | mul _ _ ha hb => simp_rw [map_mul]; exact ha.mul hb
  | inv =>
    simp_rw [P.apply_inv]
    exact (P.analyticAt_eval h).inv (P.good_coord _)
