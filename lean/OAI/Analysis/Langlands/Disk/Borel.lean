module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-!
# Borel–Carathéodory estimates for zero-free functions on a disk
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands.Disk

open Metric Complex Filter

variable {f : ℂ → ℂ} {R M : ℝ}

theorem exists_log_ball {c : ℂ} (hf : AnalyticOnNhd ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g, g c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt g (logDeriv f z) z) ∧
      ∀ z ∈ ball c R, f z = f c * exp (g z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) := fun z hz ↦
    ((hf z hz).deriv.div (hf z hz) (hn z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hgc, hg⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨g, hgc, hg, fun z hz ↦ ?_⟩
  let u := fun z => f z * exp (-g z)
  have hu (x) (hx : x ∈ ball c R) : HasDerivAt u 0 x := by
    convert! (hf x hx).differentiableAt.hasDerivAt.mul (hg x hx).neg.cexp using 1
    simp only [logDeriv, Pi.neg_apply, Pi.div_apply]
    field_simp [hn x hx]
    ring
  have eq : u z = u c := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball ..).isPreconnected
    (fun x hx ↦ (hu x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hu x hx).deriv) hz (mem_ball_self (pos_of_mem_ball hz))
  simpa [u, hgc, exp_neg, mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _)] using eq

/-- Upper and lower bounds at center/disk give both a lower bound on the half-size disk
and a bound on the derivative of the logarithmic derivative at the center. -/
theorem borel (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 (2*R)))
    (hn : ∀ z ∈ ball 0 (2*R), f z ≠ 0)
    (hM : 0 < M) (hu : ∀ z ∈ ball 0 (2*R), ‖f z‖ ≤ Real.exp M) (hl : Real.exp (-M) ≤ ‖f 0‖) :
    (∀ z : ℂ, ‖z‖ ≤ R → Real.exp (-5*M) ≤ ‖f z‖) ∧
    ‖deriv (logDeriv f) 0‖ ≤ 8*M/R^2 := by
  obtain ⟨g, h0, hg, he⟩ := exists_log_ball hf hn
  have hd : DifferentiableOn ℂ g (ball 0 (2*R)) :=
    fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  have hr : Set.MapsTo g (ball 0 (2*R)) {z | z.re ≤ 2*M} := by
    intro z hz
    have : Real.exp (-M + (g z).re) ≤ Real.exp M := by
      apply le_trans _ (hu z hz)
      rw [he z hz, norm_mul, norm_exp, Real.exp_add]
      gcongr
    exact show (g z).re ≤ _ from by linarith [Real.exp_le_exp.mp this]
  have mem {z : ℂ} (hz : ‖z‖ ≤ R) : z ∈ ball 0 (2*R) :=
    mem_ball_zero_iff.mpr (by linarith)
  have hb {z : ℂ} (hz : ‖z‖ ≤ R) : ‖g z‖ ≤ 4*M := by
    apply (borelCaratheodory_zero (by positivity) hd hr (by positivity) (mem hz) h0).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  constructor
  · intro z hz
    rw [he z (mem hz), norm_mul, norm_exp, show -5*M = -M + -(4*M) by ring, Real.exp_add]
    have hre : -(4*M) ≤ (g z).re := neg_le_of_abs_le ((abs_re_le_norm _).trans (hb hz))
    gcongr
  · have hgc : DiffContOnCl ℂ g (ball 0 R) :=
      (hd.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (by linarith)))).diffContOnCl
    have he' : logDeriv f =ᶠ[nhds 0] deriv g :=
      mem_of_superset (ball_mem_nhds _ (by positivity : 0 < 2*R)) fun z hz ↦ (hg z hz).deriv.symm
    rw [he'.deriv_eq, ← show iteratedDeriv 2 g = deriv (deriv g) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hgc
      (fun z hz ↦ hb (mem_sphere_zero_iff_norm.mp hz).le)).trans (le_of_eq (by
        norm_num [Nat.factorial]; ring))

end OAI.Analysis.Langlands.Disk
