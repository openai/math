module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidJet
public import OAI.Analysis.Langlands.FourierDefs
import OAI.Analysis.Langlands.LaplaceDecay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ConeIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# LT jet bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff

open MeasureTheory

def tilt (a δ x : ℝ) : ℝ := a*x + cone δ x

variable {w : ℝ → ℝ} {f : ℝ → ℂ} {δ a b C : ℝ} {j : ℕ} {z : ℂ}

theorem tilt_le_cone (h : |a|+δ ≤ b) : tilt a δ ≤ cone b := by
  intro x
  unfold tilt cone
  have hh := le_abs_self (a*x)
  rw [abs_mul] at hh
  exact (add_le_add hh le_rfl).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg x))

private theorem weight_est (hf : JetBound w j f C)
    (hw : tilt z.re δ ≤ w) (x : ℝ) :
    ‖Complex.exp (z*x) • f x‖ ≤ exp (-cone δ x) * C := by
  rw [norm_smul, Complex.norm_exp]
  apply le_trans (mul_le_mul_of_nonneg_left ((hf.relax hw).le x) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, tilt]
  exact le_of_eq (by ring_nf)

theorem JetBound.li (hf : JetBound w j f C)
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) : LaplaceIntegrable f z :=
  ((integrable_cone hδ).mul_const C).mono'
    (Continuous.aestronglyMeasurable (Continuous.smul
      (show Continuous (fun x : ℝ => Complex.exp (z*x)) by fun_prop) hf.smooth.continuous))
    (Filter.Eventually.of_forall (weight_est hf hw))

theorem Rapid.li (hf : Rapid w f)
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) : LaplaceIntegrable f z :=
  (hf.bound 0).li hδ hw

theorem Rapid.li_cone (hf : Rapid (cone b) f) (hz : |z.re| < b) :
    LaplaceIntegrable f z :=
  hf.li (sub_pos.mpr hz) (tilt_le_cone (by linarith))

theorem JetBound.lt_bound (hf : JetBound w j f C)
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) :
    ‖laplace f z‖ ≤ 2 / δ * C := by
  apply le_trans (norm_integral_le_of_norm_le
    ((integrable_cone hδ).mul_const C) (Filter.Eventually.of_forall (weight_est hf hw)))
  rw [integral_mul_const, integral_cone hδ]

theorem JetBound.lt_decay (hf : JetBound w j f C)
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) :
    (max 1 ‖z‖)^j * ‖laplace f z‖ ≤ 2 / δ * C := by
  rcases le_total 1 ‖z‖ with hz | hz
  · have d (k : ℕ) (hk : k ≤ j) : JetBound w 0 (iteratedDeriv k f) C :=
      (hf.lower hk).derivative
    have h := (d j le_rfl).lt_bound hδ hw
    rw [laplace_iteratedDeriv (hf.smooth.of_le (nat_le_inf j))
      (fun k hk => (d k hk).li hδ hw), norm_smul, norm_pow, norm_neg] at h
    rwa [max_eq_right hz]
  · rw [max_eq_left hz, one_pow, one_mul]
    exact hf.lt_bound hδ hw

theorem Rapid.lt_iter (hf : Rapid w f)
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) (k : ℕ) :
    laplace (iteratedDeriv k f) z = (-z)^k * laplace f z :=
  laplace_iteratedDeriv (hf.smooth.of_le (nat_le_inf k))
    (fun i _ => (hf.derivative i).li hδ hw)

open Filter
open scoped Topology

theorem tendsto_laplace {g : ℕ → ℝ → ℂ} (hg : ∀ n, JetBound w j (g n) C)
    (hfg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hδ : 0 < δ) (hw : tilt z.re δ ≤ w) :
    Tendsto (fun n => laplace (g n) z) atTop (𝓝 (laplace f z)) := by
  unfold laplace
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hg n).li hδ hw).integrable.aestronglyMeasurable)
    ((integrable_cone hδ).mul_const C) (fun n => .of_forall (weight_est (hg n) hw))
    (.of_forall fun x => (hfg x).const_smul _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
