module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.EvaluationChart
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Skew
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Convergence

/-!
# de Rham polarization identity on the boundary
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace BoundaryVariation

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V)

lemma skew (h : V.Good) : V.pairing.Skew c.nc :=
  skew_of_exp _ c.nil_nc (by rw [c.exp_nc]; exact h.isom _ _ _)

lemma pol_q (R : Pairing n) (hs : R.Skew c.nc) {a : ℂ}
    (ha : ∀ x, (V.P x).valᵀ * R.Q * (V.P x).val =
       a • V.J.map (B.loc.pt (B.U.loc x)))
    (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    (c.untwist y (Puiseux.q τ)).valᵀ * R.Q * (c.untwist y (Puiseux.q τ)).val =
      a • view B V.J y (Puiseux.q τ) := by
  have e : c.ncᴴ = c.ncᵀ := by ext; simp [nc]
  rw [b.view_q _ _ _ h, ← ha, c.raw _ _ h, transpose_mul,
    Matrix.mul_assoc _ _ R.Q, ← Matrix.mul_assoc _ _ (c.untwist _ _).val,
    ← BoundaryVariation.nc, Matrix.mul_assoc _ _ (NormedSpace.exp _), transpose_exp_preserves R hs e τ]

lemma pol_rat (R : Pairing n) (hs : R.Skew c.nc) {a : ℂ}
    (ha : ∀ x, (V.P x).valᵀ * R.Q * (V.P x).val =
       a • V.J.map (B.loc.pt (B.U.loc x)))
    (y) :
    (c.P y).valᵀ * R.Q * (c.P y).val = a • V.J.map (B.base.pt (B.D.loc y)) := by
  have p : 0 < 2*b.rad y := mul_pos (by norm_num) (b.pos _)
  have z : ‖(0:ℂ)‖ < 2*b.rad y := by rwa [norm_zero]
  have g := (c.analytic _ _ z).continuousAt
  rw [← view_zero, ← c.zero]
  exact at_zero_q (f := fun t => (c.untwist y t).valᵀ * R.Q * (c.untwist y t).val)
    (g := fun t => a • view B V.J y t) p
    (((continuous_id.matrix_transpose.continuousAt.comp g).mul continuousAt_const).mul g)
    ((analytic_view b V.J y z.le).continuousAt.const_smul a)
    (c.pol_q R hs ha y)

include c in
lemma J_unit (h : V.Good) (y) :
    IsUnit (V.J.map (B.base.pt (B.D.loc y))) := by
  obtain ⟨a,ha⟩ := h.pol
  have k : IsUnit (a • V.J.map (B.base.pt (B.D.loc y))) := by
    rw [Units.smul_def, ← c.pol_rat _ (c.skew h) ha]
    exact (((isUnit_transpose _).mpr (c.P y).isUnit).mul V.pairing.isUnit).mul (c.P y).isUnit
  simpa using k.smul a⁻¹

end BoundaryVariation

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
