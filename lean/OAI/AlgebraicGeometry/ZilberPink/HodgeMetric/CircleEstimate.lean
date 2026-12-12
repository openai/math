module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskDescent
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import Mathlib.Analysis.Complex.AbsMax

/-!
# Estimation on the rim
-/

@[expose] public section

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

/-- Right semicircle; we parametrize the circle by squaring. -/
def arcSet : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.re}

instance : CompactSpace ↥arcSet :=
  isCompact_iff_compactSpace.mp (by
    simpa [arcSet, sphere,Set.inter_def] using (isCompact_sphere (0:ℂ) 1).inter_right
      (isClosed_le (continuous_const (y := 0)) Complex.continuous_re))

def angle (z : arcSet) := Complex.log z.val / (π * Complex.I)

lemma arc_ne (z : arcSet) : z.val ≠ 0 :=
  norm_ne_zero_iff.mp (z.property.1.trans_ne one_ne_zero)

lemma angle_cont : Continuous angle := by
  refine (continuous_subtype_val.clog (fun z => ?_)).div_const _
  by_cases e : z.val.im = 0
  · exact .inl (lt_of_le_of_ne z.property.2
      (fun h => arc_ne z (Complex.ext h.symm e)))
  · exact .inr e

lemma angle_q (z : arcSet) : Puiseux.q (angle z) = z.val^2 := by
  unfold angle Puiseux.q
  rw [mul_assoc _ _ Complex.I,mul_assoc,mul_div_cancel₀ _ (by simp)]
  rw [two_mul,Complex.exp_add,Complex.exp_log (arc_ne z),sq]

lemma arc_sq_surj (w : ℂ) (h : ‖w‖ = 1) : ∃ z : arcSet, z.val ^ 2 = w := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  rw [norm_pow] at h
  have e : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  rcases le_total 0 z.re with d|d
  · exact ⟨⟨z,e,d⟩,rfl⟩
  · exact ⟨⟨-z, by simp [e], by simpa⟩,neg_sq z⟩

namespace NearbyMark

variable (b : NearbyMark B)

def rim_arg (y) (z : arcSet) := b.home y + angle z

def rim (y) (z : arcSet) := b.seat y (b.rim_arg y z)

lemma rim_q (y z) : Puiseux.q (b.rim_arg y z) = b.rad y * z.val^2 := by
  rw [rim_arg,Puiseux.q_add,b.q_home,angle_q]

lemma rim_norm (y z) : ‖Puiseux.q (b.rim_arg y z)‖ = b.rad y := by
  rw [b.rim_q,norm_mul,norm_pow,z.property.1,Complex.norm_of_nonneg (b.pos _).le]
  simp

lemma rim_ok (y z) : ‖Puiseux.q (b.rim_arg y z)‖ ≤ 2 * b.rad y :=
  (b.rim_norm y z).trans_le (by linarith [b.pos y])

lemma rim_arg_cont : Continuous (Function.uncurry b.rim_arg) :=
  (b.continuous_home.comp continuous_fst).add (angle_cont.comp continuous_snd)

lemma rim_cont : Continuous (Function.uncurry b.rim) :=
  b.cont.comp_continuous (continuous_fst.prodMk b.rim_arg_cont) (fun _ => b.rim_ok _ _)

lemma rim_surj (y) (w : ℂ) (h : ‖w‖ = b.rad y) :
    ∃ z, Puiseux.q (b.rim_arg y z) = w := by
  obtain ⟨z,e⟩ := arc_sq_surj (w / b.rad y) (by
    rw [norm_div,h,Complex.norm_of_nonneg (b.pos _).le,div_self (b.pos _).ne'])
  exact ⟨z,by rw [b.rim_q,e,mul_div_cancel₀ _ (by exact_mod_cast (b.pos _).ne')]⟩

end NearbyMark

namespace BoundaryVariation

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
variable (c : BoundaryVariation b V)

lemma peel (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    (c.untwist y (Puiseux.q τ)).val = wave c.nc (-τ) * (V.P (b.seat y τ)).val := by
  rw [c.raw y τ h,← mul_assoc,nc,← wave, ← wave_add, neg_add_cancel,wave_zero, one_mul]

lemma rim_bound (y) (w : ℂ) (hw : ‖w‖ ≤ b.rad y) :
    ∃ z : arcSet, ‖(c.untwist y w).val‖ ≤
      ‖wave c.nc (-b.rim_arg y z) * (V.P (b.rim y z)).val‖ := by
  have d : DiffContOnCl ℂ (fun z => (c.untwist y z).val) (ball 0 (b.rad y)) := by
    refine DifferentiableOn.diffContOnCl (fun z hz => (c.analytic y z ?_).differentiableAt.differentiableWithinAt)
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz))
      (by linarith [b.pos y])
  obtain ⟨x,hx,e⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self (b.pos y)⟩ d
  rw [frontier_ball _ (b.pos y).ne',mem_sphere_zero_iff_norm] at hx
  obtain ⟨z,rfl⟩ := b.rim_surj y x hx
  exact ⟨z,by rw [NearbyMark.rim,← c.peel _ _ (b.rim_ok y z)]
              exact e (show w ∈ _ from by
                rwa [closure_ball _ (b.pos y).ne',mem_closedBall_zero_iff])⟩

end BoundaryVariation
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
