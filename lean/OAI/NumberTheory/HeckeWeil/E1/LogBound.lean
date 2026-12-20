module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Log derivative difference in a disk
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.E1

open Complex Metric

/-- Growth bound for oscillation of log derivative, in a zero-free disk. -/
lemma logDeriv_dist {f : ℂ → ℂ} {a z : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ f (ball a (4 * R))) (hn : ∀ w ∈ ball a (4 * R), f w ≠ 0)
    (hb : ∀ w ∈ ball a (4 * R), ‖f w‖ ≤ ‖f a‖ * Real.exp M)
    (hz : dist z a < R) :
    dist (logDeriv f z) (logDeriv f a) ≤ (8 * M / R ^ 2) * dist z a := by
  have h4 : 0 < 4 * R := by positivity
  have ha := mem_ball_self (x := a) h4
  have hD : DifferentiableOn ℂ (logDeriv f) (ball a (4 * R)) :=
    (hd.deriv isOpen_ball).div hd hn
  -- Construct logarithm `F` (up to additive constant).
  obtain ⟨F, hF⟩ := hD.isExactOn_ball
  have hv (w) (hw : w ∈ ball a (4 * R)) :
      HasDerivAt (fun x => f x * exp (-F x)) 0 w := by
    convert! (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul
      ((hF w hw).neg.cexp) using 1
    rw [logDeriv_apply]; field_simp [hn w hw]; ring
  have hc (w) (hw : w ∈ ball a (4 * R)) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a (4 * R)).isPreconnected
      (fun w hw => (hv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hv w hw).deriv) ha hw
  have hre (w) (hw : w ∈ ball a (4 * R)) : (F w - F a).re ≤ M := by
    have h := (congrArg norm (hc w hw)).le
    simp only [norm_mul, norm_exp, neg_re] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (hb w hw) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add, mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn a ha)),
      Real.exp_le_exp] at h'
    rw [sub_re]; linarith
  have hf : DifferentiableOn ℂ F (ball a (4 * R)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  -- Borel-Carathéodory bounds its oscillation.
  have half (w) (hw : w ∈ ball a (2 * R)) : dist (F w) (F a) ≤ 2 * M := by
    have hmap : MapsTo (fun y => y + a) (ball (0 : ℂ) (4 * R)) (ball a (4 * R)) := by
      intro y hy; simpa [mem_ball, dist_eq_norm] using hy
    have hwd : ‖w - a‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := borelCaratheodory_zero hM
      ((hf.comp (by fun_prop) hmap).sub_const (F a))
      (fun y hy => hre _ (hmap hy)) h4
      (mem_ball_zero_iff.mpr (show ‖w - a‖ < 4 * R by linarith)) (by simp)
    simp only [Function.comp_apply, sub_add_cancel] at h
    rw [dist_eq_norm]
    apply h.trans
    rw [div_le_iff₀ (by linarith)]
    gcongr; linarith
  have sub : ball a R ⊆ ball a (4 * R) := ball_subset_ball (by linarith)
  -- Use Schwarz lemma to bound log derivative, then again to bound its difference.
  have first (w) (hw : w ∈ ball a R) : ‖logDeriv f w‖ ≤ 4 * M / R := by
    have hs : ball w R ⊆ ball a (2 * R) := by
      intro y hy; rw [mem_ball] at hy hw ⊢; linarith [dist_triangle y w a]
    rw [← (hF w (sub hw)).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hf.mono (hs.trans
      (ball_subset_ball (by linarith)))) ?_ hR
    intro y hy
    rw [mem_closedBall]
    linarith [dist_triangle_right (F y) (F w) (F a), half y (hs hy),
      half w (hs (mem_ball_self hR))]
  rw [show 8 * M / R ^ 2 = (4 * M / R + 4 * M / R) / R by ring]
  refine dist_le_div_mul_dist_of_mapsTo_ball (hD.mono sub) ?_ hz
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le ..).trans (add_le_add (first w hw) (first a (mem_ball_self hR)))

end OAI.NumberTheory.HeckeWeil.E1
