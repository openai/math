module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FaceNeighborhood
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.VerticalStep
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SamplePaths
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskBound

/-!
# Single stride including the face deformation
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

open Metric
open scoped Real

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

theorem slur : Generous fun m K =>
    ∀ {d : Depth} {y a r}, FaceChart B y a d r →
      ∀ {s : ℂ}, ‖s‖ < r/3 →
        ∀ {t τ}, K*d.u ≤ t → ‖Puiseux.q τ‖ = Real.exp (-t) → |τ.re| ≤ 1 →
        let z := leg B y a s
        ‖Puiseux.q τ‖ ≤ 2*b.rad z ∧ Launch (c m) y a s τ (b.seat z τ) ∧
          SmoothGaugeBound K (gauge b (V m) y t) (b.seat z τ) (V m) := by
  start_wallet 2
  intro m K w d y a r k s hs t τ ht depth re z
  have sh {x} (hx : WithinBound (d.jar m) (bulk B x) (.const 2)) :
      Real.exp (-t + 6 * π) ≤ b.rad x ∧ ‖Puiseux.q τ‖ < 2 * b.rad x := by
    have v := (deep.use w) ht ((WithinBound.fixed (x := Real.exp (6*π))).mul
      (Depth.raise (b.radic.pay hx) t))
    rw [← div_eq_mul_inv,div_lt_iff₀ (b.pos x)] at v
    have l : Real.exp (-t + 6 * π) ≤ b.rad x := by
      rw [add_comm,Real.exp_add,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      refine v.le.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (half_le_self
        ((mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.one)).trans ht))) (b.pos _).le
    rw [depth]
    exact ⟨l, ((Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))).trans l).trans_lt
      (by linarith [b.pos x])⟩
  have es : ‖s‖ < r := hs.trans (by linarith [k.pos])
  refine ⟨(sh (k.light es m)).2.le,?_,?_⟩
  · obtain ⟨p,hp⟩ := leg_point B _ _ _ (k.clear es)
    exact b.launch (c m) p _ _ _ hp (fun i =>
      (sh (FaceChart.light_bulk m (by rw [bulk,hp]; exact k.radial es i))).2.le)
  have y0 := (sh (k.light (show ‖(0:ℂ)‖ < r by rw [norm_zero]; exact k.pos) m)).1
  rw [leg_start] at y0
  have v := horizontal_step b (h.good m) y y0 depth re
  have u := step_small (h.good m) (show 0 < r/3 by linarith [k.pos])
    (show dist s 0 ≤ r/3 by simpa using hs.le)
    (f := fun s => b.seat (leg B y a s) τ)
    (fun x hx =>
      have bnd : ‖x‖ < r := by simpa [show 3*(r/3)=r by ring] using hx
      b.slice (k.leg_slice bnd) analyticAt_const (sh (k.light bnd m)).2)
  rw [leg_start] at u
  intro e S f
  have roof := (WithinBound.fixed (x := (32:ℝ))).mul (h.roof.pay m)
  exact ((v.trans u).control (gauge_reads b (h.good m) y t) (.frame f)).trans
    ((WithinBound.zexp.pay (roof.add roof)).zpay w)

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
