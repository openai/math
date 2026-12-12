module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# Matched factors at the boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter Tangent Coefficients
open scoped _root_.Topology

variable [Current] {D U S : Hall}
  {n : Type} [DecidableEq n] [Fintype n]

structure MatchedFactors (e : Edge D.A U.A) (L R : Coeff U n) (j : Hom S D) where
  match_ (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : GL n ℚ
  ar (s t : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom)
      (b : MarkedRay U e (j.pt (S.loc t)).toRingHom) (r : S.Route (S.loc s) (S.loc t)) :
    R.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r)) *
        GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (match_ s a) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (match_ t b) *
        L.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r))
  cmp (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) :
    Tendsto (fun i =>
      (R.P (a.lift i))⁻¹ *
        GeneralLinearGroup.map (algebraMap ℚ ℂ) (match_ s a) * L.P (a.lift i))
      (𝓝[>] 0) (𝓝 1)
  turn (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) :
    L.tr (a.lift 1) (a.lift 1) a.inertia = 1 ∧
      R.tr (a.lift 1) (a.lift 1) a.inertia = 1
