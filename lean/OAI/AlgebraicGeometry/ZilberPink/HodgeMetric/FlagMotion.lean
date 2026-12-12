module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskBound
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.EvaluationChart
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Displacement
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Motion of the extended flag frame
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

open FlagGeneration.GrowthBounds MatrixAnalytic

namespace BoundaryVariation

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
variable (c : BoundaryVariation b V)
variable (g : Matrix n n B.A) (y : B.D.Mark) (τ : ℂ)

@[expose] def play (z) :=
  wave c.nc τ * (c.untwist y z).val * view B g y z

lemma play_zero :
    c.play g y τ 0 =
      wave c.nc τ * (c.P y).val * g.map (B.base.pt (B.D.loc y)) := by
  rw [play,c.zero,view_zero]

lemma play_analytic (z) (hz : ‖z‖ < 2*b.rad y) :
    AnalyticAt ℂ (c.play g y τ) z :=
  (analyticAt_const.matrix_mul (c.analytic y z hz)).matrix_mul
    (analytic_view b g y hz.le)

lemma play_inv :
    (c.play g y τ 0)⁻¹ =
      (g.map (faceVal B y))⁻¹ * ((c.P y)⁻¹.val * wave c.nc (-τ)) := by
  rw [play_zero,Matrix.mul_inv_rev, Matrix.mul_inv_rev,← coe_units_inv,
    Matrix.inv_eq_right_inv (show wave c.nc τ * wave c.nc (-τ) = 1 by
      rw [← wave_add, add_neg_cancel,wave_zero])]
  rfl

lemma play_unit (u : IsUnit (g.map (faceVal B y))) :
    IsUnit (c.play g y τ 0) := by
  rw [play_zero]
  exact ((wave_unit _ _).mul (c.P y).isUnit).mul u

lemma play_accurate (t : ℝ) (e) (hg : V.Adapts g e)
    (u : IsUnit (g.map (faceVal B y))) (hz : ‖Puiseux.q τ‖ ≤ 2*b.rad y)
    (h : let D := c.play g y τ (Puiseux.q τ) * (c.play g y τ 0)⁻¹
         ‖D - 1‖ ≤ Real.exp (-t/2) ∧ IsUnit D ∧ ‖D⁻¹‖ ≤ 2) :
    Accurate c y τ (b.seat y τ) t := by
  let x := b.seat y τ
  let D := h.2.1.unit
  refine ⟨D,h.1,?_⟩
  let s := B.loc.pt (B.U.loc x)
  have base := c.play_unit g y τ u
  have e : D.val * c.play g y τ 0 = (V.P x).val * g.map s := by
    rw [show D.val = _ from h.2.1.unit_spec,mul_assoc, nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp base),mul_one,play,b.view_q _ _ _ hz,c.raw y τ hz]
    rfl
  have su : IsUnit (g.map s) := by
    have p := D.isUnit.mul base
    rw [e,isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at p
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr p.2)
  rw [PeriodVariation.F, c.F,hg _ su,hg _ u]
  simp only [← FlagInterpolation.push_mul]
  rw [← e,c.play_zero,mul_assoc,mul_assoc,wave]

end BoundaryVariation

lemma view_paid (b : NearbyMark B) {s t} : BoundExists fun u =>
    ∀ {r} {n : Type} [Fintype n] {g : Matrix n n B.A} {y z},
      ‖z‖ ≤ 2*b.rad y → WithinBound r (bulk B y) s → WithinBound r g t →
      WithinBound r (view B g y z) u := by
  start_ticket
  intro r n _ g y z hz hy hg
  have v := b.small y z hz
  have l := (WithinBound.fixed.mul hy).of_le
    ((by norm_num : (0:ℝ) ≤ 2).trans (two_le_mass _ _)) v.2
  rw [← room_coord _ v.1] at l
  exact WithinBound.mat (fun i j => (afford_eval B).pay l (hg.entry i j))

open scoped Real

lemma arg_paid : BoundExists fun u => ∀ m d {t} (_ : 0 ≤ t) {τ},
    ‖Puiseux.q τ‖ = Real.exp (-t) → |τ.re| ≤ 1 →
    WithinBound ((Depth.tall d t).jar m) τ u := by
  start_ticket
  intro m d t ht τ e r
  rw [Puiseux.norm_q,Real.exp_injective.eq_iff,neg_mul,neg_mul,neg_inj] at e
  have i : τ.im = t * (2*π)⁻¹ := by rw [← div_eq_mul_inv]; exact (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [← Complex.re_add_im τ,i]
  exact (WithinBound.fixed.of_abs_le r).ofReal.add
    (((Depth.tall_t.pay m d ht).mul WithinBound.fixed).ofReal.mul WithinBound.fixed)

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

lemma tilt {S : Set B.D.Mark} (W : Window S) {q a s p} : Generous fun m K =>
    ∀ {d : Depth} {y} (_ : y ∈ S) {g : Matrix (n m) (n m) B.A} {e},
      (V m).Adapts g e →
      WithinBound (d.jar m) g q → WithinBound (d.jar m) (bulk B y) a →
      IsUnit (g.map (faceVal B y)) → WithinBound (d.jar m) (g.map (faceVal B y))⁻¹ s →
      WithinBound (d.jar m) ((c m).P y) p →
      ∀ {τ t}, K * d.u ≤ t → ‖Puiseux.q τ‖ = Real.exp (-t) → |τ.re| ≤ 1 →
        ‖Puiseux.q τ‖ ≤ 2 * b.rad y →
        Accurate (c m) y τ (b.seat y τ) t := by
  start_wallet 1
  intro m K w d y hy g e hg lg ly u li lP τ t ht depth re hz
  have tn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.one)).trans ht
  have lτ := arg_paid.pay m d tn depth re
  have hc := (h.rank m).zthaw ((d.tall t).jar m).scale
  have lr := Depth.raise (b.radic.pay ly) t
  let Y := (c m).play g y τ
  have id : Y 0 * (Y 0)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    ((c m).play_unit g y τ u))
  have ly' := Depth.raise ly t
  have l0 := WithinBound.matMul hc (Depth.raise li t)
    (WithinBound.matMul hc (Depth.raise lP.unitInv.val t) (h.chords.pay m lτ.neg))
  rw [← BoundaryVariation.play_inv] at l0
  exact (c m).play_accurate _ y τ t e hg u hz
    ((wink.use w) ht hc (b.pos y) lr (fun z => Y z * (Y 0)⁻¹) id
      (fun z hz =>
        have hz' : ‖z‖ < 2*b.rad y := hz.trans (by linarith [b.pos y])
        ⟨(((c m).play_analytic _ _ τ z hz').matrix_mul analyticAt_const).differentiableAt,
          WithinBound.matMul hc (WithinBound.matMul hc
            (WithinBound.matMul hc (h.chords.pay m lτ) ((h.disk W).pay y hy ly' z hz.le))
            ((view_paid b).pay hz'.le ly' (Depth.raise lg t))) l0⟩) _ depth.le)

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
