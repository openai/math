module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Quantitative
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Wedge.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star.StarCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Star.Overlap
import Mathlib.Tactic.Module

/-!
# Wedge recovery

After exchange recovers a Euclidean cone, use star on two unit rays.
If they're not antipodal, angular overlap on that cone gives a strict first-order saving
in scaled star cost, contradicting the curvature lower bound at large height.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Real

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Tensor.Price X ℚ} {S : Set E} {site : E → ℝ → X}

open Tensor Classical
open scoped RealInnerProductSpace

variable [FiniteDimensional ℝ E]

namespace Star

private structure Patch (p : Price X ℚ) (S : Set E) (site : E → ℝ → X) : Prop where
  dist : ∀ x ∈ S, ∀ y ∈ S, ∀ t u,
    d p site x y t u = √(‖x-y‖^2 + (t-u)^2)
  width : ∀ s : Finset (WithLp 2 (E × ℝ)), (∀ v ∈ s, v.fst ∈ S) →
    meanWidth s = p.width .trivial (s.image fun v => site v.fst v.snd)

private theorem patch [WidthAPI] [CurvatureAPI]
    (w : Wedge p S site) : Patch p S site := by
  have d' := fun (x : E) hx (y : E) hy =>
    w.recover_exchange (x := x) (y := y) hx hy
  refine ⟨d', fun s hs => ?_⟩
  have cv : Convex ℝ {v : WithLp 2 (E × ℝ) | v.fst ∈ S} :=
    fun _ hx _ hy _ _ ha hb _ => w.add_mem (w.smul_mem ha hx) (w.smul_mem hb hy)
  symm
  refine w.law.width_eq_patch rfl _ cv ?_ s (fun v hv => hs v hv)
  intro a ha b hb
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
  simpa [d] using d' _ ha _ hb a.snd b.snd

variable (P : Patch p S site)
include P

private theorem quad (a u v x y : E) (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (e : a + (1/2:ℝ) • x = u) (f : a + (1/2:ℝ) • y = v)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) (dot : ⟪x,y⟫ = cos θ) {h : ℝ} (hp : 0 < h) :
    h * (p.width .trivial {site a 0, site a h, site u (h/2), site v (h/2)} - h)
      ≤ 1/2 - (π - θ - sin θ) / (4 * π) := by
  have base : meanWidth {pt a 0, pt a h} = h := by
    rw [P.width _ (by simp [pt,ha]), Finset.image_insert, Finset.image_singleton]
    change d p site a a 0 h = h
    rw [P.dist a ha a ha]
    simp [hp.le]
  have b := canopy a x y hx hy hθ dot hp
  rw [base, e, f, P.width _ (by simp [pt,ha,hu,hv])] at b
  simp only [Finset.image_insert, Finset.image_singleton] at b
  exact b.trans_eq (by field_simp; ring)

private theorem upper (w : Wedge p S site) (x : Bool → E) (hx : ∀ i, x i ∈ S)
    (hn : ∀ i, ‖x i‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    (dot : ⟪x false,x true⟫ = cos θ) {h : ℝ} (hp : 0 < h) :
    h * (cost p starGate (stars site x 0) (stars site x h) - h * (3 * Real.log 2)) ≤
      (1 - (π - θ - sin θ) / (4 * π)) * Real.log 2 := by
  let y i := (1/2:ℝ) • x i
  have hy i : y i ∈ S := w.smul_mem (by norm_num) (hx i)
  have e i : 0 + (1/2:ℝ) • x i = y i := zero_add _
  have mid := quad P 0 _ _ _ _ w.zero_mem (hy _) (hy _) (hn _) (hn _)
    (e _) (e _) hθ dot hp
  have leaf i :
      h * (p.width .trivial {site (x i) 0, site (x i) h, site (y i) (h/2)} - h) ≤ 1/4 := by
    have nx : ‖-x i‖ = 1 := by simpa using hn i
    have f : x i + (1/2:ℝ) • (-x i) = y i := by unfold y; module
    have b := quad P _ _ _ _ _ (hx i) (hy i) (hy i) nx nx f f
      (θ := 0) ⟨le_rfl,pi_pos.le⟩ (by rw [real_inner_self_eq_norm_sq, nx]; simp) hp
    simp only [sin_zero, sub_zero, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at b
    exact b.trans_eq (by field_simp; ring)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (cost_le w.law _ _ (fun i => site (y i) (h/2))) le_rfl) hp.le)
  rw [← mul_assoc h 3, ← sub_mul, ← mul_assoc, mul_le_mul_iff_left₀ hl]
  simp only [stars, Option.elim]
  linarith [leaf false, leaf true]

end Star

public theorem starTheorem [WidthAPI] [CurvatureAPI] :
    StarTheorem := by
  intro X E _ _ _ p S site w x hx hn θ hθ dot v curve
  have P := Star.patch w
  let k := (1 - (π - θ - sin θ) / (4 * π)) * Real.log 2
  have hk : 0 ≤ k := by
    refine mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_))
      (log_nonneg (by norm_num))
    linarith [hθ.1, sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2, pi_pos]
  let z (i : Option Bool) := i.elim 0 x
  have hz : ∀ i, z i ∈ S := by rintro (_|i); exact w.zero_mem; exact hx i
  rw [mul_assoc, mul_comm (log 2)]
  refine w.charge none hk z hz curve ?_
  intro h hp
  norm_num [Nat.card_eq_fintype_card]
  exact Star.upper P w x hx hn hθ dot hp

public theorem recovery [WidthAPI] [CurvatureAPI] :
    RecoveryTheorem := by
  intro X E _ _ _ p S site w
  have P := Star.patch w
  refine ⟨P.dist, fun x hx hn curve => ?_⟩
  have abs := abs_real_inner_le_norm (x false) (x true)
  rw [hn, hn, mul_one, abs_le] at abs
  let θ := arccos ⟪x false, x true⟫
  have dot : ⟪x false,x true⟫ = cos θ := (cos_arccos abs.1 abs.2).symm
  have hθ : θ ∈ Set.Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have b := starTheorem w x hx hn θ hθ dot _ curve
  have eq : θ = π := by
    by_contra ne
    have hs := sin_lt (sub_pos.mpr (hθ.2.lt_of_ne ne))
    rw [sin_pi_sub] at hs
    have hc : 1 - (π - θ - sin θ) / (4 * π) < 1 :=
      sub_lt_self _ (div_pos (sub_pos.mpr hs) (by positivity))
    exact b.not_gt (mul_lt_of_lt_one_right (mul_pos (by norm_num) (log_pos (by norm_num))) hc)
  rw [eq, cos_pi] at dot
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_add_sq_real, dot, hn, hn]
  norm_num

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
