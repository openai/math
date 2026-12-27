module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

/-!
# Hadamard formula: disk estimate

Let `f` be entire, nonzero at zero. Extract the zeros in a large closed disk of radius `R`,
and divide out linear factors to obtain a `g` with no zeros there. If
`‖f‖ ≤ exp M * ‖f 0‖` on the circle of radius `2R`, this gives an upper bound `M` for
the real part of `log(g/g(0))` on the disk of radius `R`. Hence on a disk of radius `R/4`,
the second derivative of this logarithm is bounded by `O(M/R²)`.
The result is a bound on the difference between logarithmic derivatives at two points
after subtracting the contribution from the zeros.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc

open Set Filter Topology Metric Complex
variable {R M : ℝ}

private lemma logOn {g : MFunc} (hR : 0 < R)
    (hg : ∀ x ∈ ball 0 R, g.ord x = 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ (∀ x ∈ ball 0 R, HasDerivAt L (logDeriv g x) x) ∧
      ∀ x ∈ ball 0 R, g x = g 0 * exp (L x) := by
  have hd : DifferentiableOn ℂ g (ball 0 R) :=
    fun x hx => (analyticAt (hg x hx)).differentiableAt.differentiableWithinAt
  have hn (x) (hx : x ∈ ball 0 R) : g x ≠ 0 := ord_zero.mp (hg x hx)
  have h : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨L, h0, hL⟩ := h.isExactOn_ball.with_val_at 0 0
  refine ⟨L, h0, hL, ?_⟩
  have de : DifferentiableOn ℂ (fun x => exp (L x)) (ball 0 R) :=
    fun x hx => (hL x hx).cexp.differentiableAt.differentiableWithinAt
  have he : EqOn (logDeriv g) (logDeriv fun x => exp (L x)) (ball 0 R) := by
    intro x hx
    rw [logDeriv_apply (fun x => exp (L x)), (hL x hx).cexp.deriv]
    field_simp
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hd de isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ _ => exp_ne_zero _) hn).mp he
  have : g 0 = c := by simpa [h0] using hc (mem_ball_self hR)
  rw [this]
  exact fun _ hx => hc hx

private lemma deriv_deriv_le {L : ℂ → ℂ} (hR : 0 < R) (hM : 0 < M)
    (hL : DifferentiableOn ℂ L (ball 0 R)) (h0 : L 0 = 0)
    (hb : MapsTo L (ball 0 R) {z | z.re ≤ M}) (x) (hx : x ∈ ball 0 (R/4)) :
    ‖deriv (deriv L) x‖ ≤ 64 * M / R^2 := by
  have sub : closedBall x (R/4) ⊆ ball 0 (R/2) :=
    closedBall_subset_ball' (by rw [mem_ball] at hx; linarith)
  have sub' : ball (0 : ℂ) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have he : DiffContOnCl ℂ L (ball x (R/4)) := DifferentiableOn.diffContOnCl <|
    hL.mono (closure_ball_subset_closedBall.trans (sub.trans sub'))
  have he' (y) (hy : y ∈ sphere x (R/4)) : ‖L y‖ ≤ 2 * M := by
    have h := sub (sphere_subset_closedBall hy)
    refine (borelCaratheodory_zero hM hL hb hR (sub' h) h0).trans ?_
    rw [mem_ball, dist_zero_right] at h
    rw [div_le_iff₀ (by linarith)]
    gcongr
    linarith
  rw [← iteratedDeriv_one (f := L), ← iteratedDeriv_succ]
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) he he').trans_eq ?_
  norm_num [Nat.factorial]
  ring

private lemma zeroFreeDisk {g : MFunc} (hR : 0 < R) (hM : 0 < M)
    (hg : ∀ x ∈ ball 0 R, g.ord x = 0)
    (hb : ∀ x ∈ ball 0 R, ‖g x‖ ≤ ‖g 0‖ * Real.exp M)
    {z w} (hz : z ∈ ball 0 (R/4)) (hw : w ∈ ball 0 (R/4)) :
    ‖logDeriv g z - logDeriv g w‖ ≤ 64 * M / R^2 * ‖z - w‖ := by
  obtain ⟨L, h0, hL, he⟩ := logOn hR hg
  have hd : DifferentiableOn ℂ L (ball 0 R) :=
    fun x hx => (hL x hx).differentiableAt.differentiableWithinAt
  have hre : MapsTo L (ball 0 R) {z | z.re ≤ M} := by
    intro x hx
    have h := hb x hx
    have hp := norm_pos_iff.mpr (ord_zero.mp (hg 0 (mem_ball_self hR)))
    rwa [he x hx, norm_mul, norm_exp, mul_le_mul_iff_right₀ hp, Real.exp_le_exp] at h
  have sub : ball (0 : ℂ) (R/4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  rw [← (hL z (sub hz)).deriv, ← (hL w (sub hw)).deriv]
  exact (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => (hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (sub hx)))
    (deriv_deriv_le hR hM hd h0 hre) hw hz

variable {f : MFunc}

private theorem norm_remainder_le (hR : 0 < R)
    (hf : ∀ x, 0 ≤ f.ord x) (h0 : f.ord 0 = 0)
    (hb : ∀ x, ‖x‖ = 2*R → ‖f x‖ ≤ ‖f 0‖ * Real.exp M)
    (x) (hx : x ∈ ball 0 R) :
    ‖f.remainder (f.cuts (isCompact_closedBall 0 R)) x‖ ≤
      ‖f.remainder (f.cuts (isCompact_closedBall 0 R)) 0‖ * Real.exp M := by
  have hd : Differentiable ℂ (f.remainder (f.cuts (isCompact_closedBall 0 R))) := by
    intro y
    apply (ord_nonneg.mp ?_).differentiableAt
    rw [ord_rem]; split <;> simp [hf]
  have hx' : x ∈ ball 0 (2*R) := ball_subset_ball (by linarith) hx
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl ?_
    (subset_closure hx')
  rw [frontier_ball _ (by positivity)]
  intro y hy
  rw [mem_sphere, dist_zero_right] at hy
  let s := f.cuts (isCompact_closedBall 0 R)
  have hf0 : 0 ∉ s := by simp [s, mem_cuts, h0]
  have hn : ¬ ‖y‖ ≤ R := by linarith
  have hf1 : y ∉ s := by simp [s, mem_cuts, hn]
  have hfy : (f.factors s).ord y = 0 := by rw [ord_factors, _root_.ite_eq_right hf1]
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (ord_zero.mp hfy)), ← f.norm_eq hf1]
  refine (hb y hy).trans ?_
  rw [f.norm_eq hf0, mul_assoc]
  gcongr
  rw [f.norm_factors hf0, f.norm_factors hf1]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro a ha
  rw [zero_sub, norm_neg]
  exact zpow_le_zpow_left₀ (hf a) (norm_nonneg _) (by
    linarith [mem_closedBall_zero_iff.mp (mem_cuts.mp ha).1, norm_sub_norm_le y a])

public theorem disk_estimate (hR : 0 < R) (hM : 0 < M)
    (hf : ∀ x, 0 ≤ f.ord x) (h0 : f.ord 0 = 0)
    (hb : ∀ x, ‖x‖ = 2*R → ‖f x‖ ≤ ‖f 0‖ * Real.exp M)
    {z w} (hz : ‖z‖ < R/4) (hw : ‖w‖ < R/4) :
    ‖f.reg z - f.reg w -
      ∑ a ∈ f.cuts (isCompact_closedBall 0 R), (f.ord a : ℂ) * ((z-a)⁻¹ - (w-a)⁻¹)‖ ≤
      64 * M / R^2 * ‖z-w‖ := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, ← log_rem_cuts, ← log_rem_cuts]
  · apply zeroFreeDisk hR hM _ (norm_remainder_le hR hf h0 hb)
      (by simpa using hz) (by simpa using hw)
    intro x hx
    exact f.ord_rem_cuts _ (ball_subset_closedBall hx)
  all_goals rw [mem_closedBall_zero_iff]; linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
