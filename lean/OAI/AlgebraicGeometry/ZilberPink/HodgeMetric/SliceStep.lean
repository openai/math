module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Travel costs from slices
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

open Metric Filter _root_.Topology

variable {V : PeriodVariation B n} (hv : V.Good)
include hv

/-- Logarithmic derivative bound on a disk of twice the radius. -/
lemma lift_bound {z : ℂ} {r : ℝ} (rp : 0 < r)
    {f : ℂ → B.U.Mark}
    (h : ∀ w ∈ ball z (2*r), Slice B.open f w) (v) :
    DifferentiableAt ℝ (fun w => fee V (f w) v) z ∧
    ‖fderiv ℝ (fun w => fee V (f w) v) z‖ ≤ 32 * cap V.vine.pair / r := by
  refine stride (F := V.F ∘ f) rp ?_ v
  intro w hw
  have wm := closedBall_subset_ball (show r < 2*r by linarith) hw
  exact (isOpen_ball.eventually_mem wm).mono fun _ h' =>
    ⟨(hv.vine_anti _).1,hv.horizontal_slice (h _ h')⟩

lemma step_small {z w : ℂ} {r : ℝ} (rp : 0 < r) (hw : dist w z ≤ r)
    {f : ℂ → B.U.Mark} (h : ∀ u ∈ ball z (3*r), Slice B.open f u) :
    Step V (f z) (f w) (32 * cap V.vine.pair) := by
  intro v
  have k : 0 ≤ 32 * cap V.vine.pair / r :=
    div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans cap_ge_one)) rp.le
  have e (x) (hx : x ∈ closedBall z r) := lift_bound hv (z := x) rp
    (fun y hy => h y (mem_ball.mpr (by
      rw [mem_closedBall] at hx; rw [mem_ball] at hy
      linarith [dist_triangle y x z]))) v
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact ((convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (e x hx).1) (fun x hx => (e x hx).2)
    (mem_closedBall_self rp.le) hw).trans
      ((mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) k).trans_eq
        (div_mul_cancel₀ _ rp.ne'))

omit hv in
private lemma end_le {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, ∃ d, HasDerivWithinAt f d (Set.Icc a b) x ∧ 0 ≤ d) :
    f a ≤ f b := by
  choose! d hd dp using h
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => dp x (interior_subset hx)) ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab

lemma step_path {a b : ℝ} (hab : a ≤ b) (f : ℝ → B.U.Mark)
    (p : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∃ (r : ℝ) (g : ℂ → B.U.Mark) (d : ℝ),
      0 < r ∧ (∀ z ∈ ball (x:ℂ) r, Slice B.open g z) ∧
      (∀ᶠ (t:ℝ) in 𝓝[Set.Icc a b] x, g t = f t) ∧
      HasDerivAt p d x ∧ r⁻¹ ≤ d) :
    Step V (f a) (f b) (64 * cap V.vine.pair * (p b - p a)) := by
  intro v
  let l t := fee V (f t) v
  let K := 64 * cap V.vine.pair
  let P t := K * p t
  have e x (hx : x ∈ Set.Icc a b) :
      ∃ d m, HasDerivWithinAt P d (Set.Icc a b) x ∧
        HasDerivWithinAt l m (Set.Icc a b) x ∧ -d ≤ m ∧ m ≤ d := by
    obtain ⟨r,g,d,rp,s,w,pd,le⟩ := h x hx
    obtain ⟨diff,bnd⟩ := lift_bound hv (half_pos rp) (f := g) (z := x)
      (by simpa [show 2 * (r/2) = r by ring] using s) v
    refine ⟨_,_,(pd.const_mul K).hasDerivWithinAt,
      (diff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).ofReal_comp)).hasDerivWithinAt.congr_of_eventuallyEq
        (w.mono fun _ e => congrArg (fun u => fee V u v) e.symm)
        (congrArg (fun u => fee V u v) (w.self_of_nhdsWithin hx).symm),
      abs_le.mp ?_⟩
    rw [← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [Complex.ofReal_one,norm_one,mul_one]
    exact bnd.trans ((show _ = K*r⁻¹ by rw [div_eq_mul_inv, inv_div]; unfold K; ring).trans_le
      (mul_le_mul_of_nonneg_left le
        (mul_nonneg (by norm_num) (zero_le_one.trans cap_ge_one))))
  choose d m pd lm n u using e
  have p1 := end_le hab (fun x hx => ⟨_,(pd x hx).add (lm x hx),by linarith [n x hx]⟩)
  have p2 := end_le hab (fun x hx => ⟨_,(pd x hx).sub (lm x hx),sub_nonneg.mpr (u x hx)⟩)
  simp [P,K,l] at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
