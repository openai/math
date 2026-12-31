module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Wedge shifts

Transfer uniform real-repricing continuity at heights bounded below
through any label stencil covering the whole upper tube.
Small real displacements lift (finite dimensionality). Also all
heights can be lifted with a common positive lower bound:
use the covering property with a slight margin, translating the whole
assignment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open LatticeModifications Lab

variable {σ ι : Type} [Fintype σ] [Fintype ι]

private lemma real_range (s : Stencil σ ι) (h : s.Covers (orthant ι)) :
    s.route.vec.range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro x
  have zi : ic (1 : ι → ℝ) ∈ (orthant ι).tube := by
    change ∀ i, 0 < im (ic (1 : ι → ℝ)) i
    rw [im_ic]
    intro; exact one_pos
  have zj : ic (1 : ι → ℝ) + rc x ∈ (orthant ι).tube := by
    change ∀ i, 0 < im (ic _ + rc x) i
    rw [map_add,im_rc,add_zero]; exact zi
  obtain ⟨a,_,ha⟩ := h zi
  obtain ⟨b,_,hb⟩ := h zj
  use re (b - a)
  rw [← Route.re_lin, Route.lin_sub, ha,hb, add_sub_cancel_left,re_rc]

lemma height_lift (s : Stencil σ ι) (h : s.Covers (orthant ι)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ι → ℂ, (∀ i, 1 ≤ (z i).im) →
      ∃ q, (∀ i, c ≤ (q i).im) ∧ s.route q = z := by
  obtain ⟨d, dp, tiny⟩ := Metric.continuous_iff.mp
    (Route.continuous_vec s.route) (0 : σ → ℝ) 1 one_pos
  rw [map_zero] at tiny
  let e : σ → ℝ := fun _ => d / 2
  have small : dist e 0 < d := by
    rw [dist_zero_right, pi_norm_lt_iff dp]
    intro i
    change ‖d/2‖ < d
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have a := tiny e small
  rw [dist_zero_right, pi_norm_lt_iff one_pos] at a
  refine ⟨d/2, by positivity, fun z hz => ?_⟩
  have zj : z - s.route.lin (ic e) ∈ (orthant ι).tube := by
    change ∀ i, 0 < im _ i
    rw [map_sub,Route.lin_ic,im_ic]
    intro i
    exact sub_pos.mpr ((le_abs_self _).trans_lt (lt_of_lt_of_le (a i) (hz i)))
  obtain ⟨q,hq,hq'⟩ := h zj
  refine ⟨q + ic e, ?_, by rw [Route.move,hq',sub_add_cancel]⟩
  change ∀ i, d/2 ≤ im (q+ic e) i
  rw [map_add, im_ic]
  exact fun i => le_add_of_nonneg_left (hq i).le

lemma horizontal_lift (s : Stencil σ ι) (h : s.Covers (orthant ι)) {r : ℝ} (rpos : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ι → ℝ, ‖x‖ < d →
      ∃ y : σ → ℝ, ‖y‖ < r ∧ ∀ q, s.route (q + rc y) = s.route q + rc x := by
  obtain ⟨g,right⟩ := LinearMap.exists_rightInverse_of_surjective _ (real_range s h)
  obtain ⟨d,p,tiny⟩ := Metric.continuous_iff.mp
    g.continuous_of_finiteDimensional (0 : ι → ℝ) r rpos
  simp only [map_zero,dist_zero_right] at tiny
  refine ⟨d,p,fun x hx => ⟨g x, tiny x hx, fun q => ?_⟩⟩
  rw [Route.move,Route.real, ← LinearMap.comp_apply s.route.vec,right]; rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

