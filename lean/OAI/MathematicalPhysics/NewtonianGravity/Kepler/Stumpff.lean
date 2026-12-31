module

public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.SmoothSeries
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open FormalMultilinearSeries

private def F (i : ℕ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (fun n => ((i + 2 * n).factorial : ℝ)⁻¹)

private def term (i : ℕ) (e : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (2 * e) ^ n * s ^ (i + 2 * n) / ((i + 2 * n).factorial : ℝ)

private theorem entire (i : ℕ) (x : ℝ) : x ∈ Metric.eball 0 (F i).radius := by
  have h : (F i).radius = ⊤ := by
    apply top_unique
    rw [← NormedSpace.expSeries_radius_eq_top ℝ ℝ]
    change (ofScalars ℝ (fun n => (n.factorial : ℝ)⁻¹)).radius ≤ _
    apply radius_le_of_le
    intro n
    rw [F, ofScalars_norm, ofScalars_norm]
    simp only [norm_inv, Real.norm_natCast]
    gcongr
    omega
  simp [h]

private theorem hasSum_term (i : ℕ) (e s : ℝ) :
    HasSum (fun n => term i e n s) (s ^ i * (F i).sum (2 * e * s ^ 2)) := by
  refine ((F i).hasSum (entire i _)).mul_left (s ^ i) |>.congr_fun ?_
  intro n
  simp only [term, F, ofScalars_apply_eq, smul_eq_mul, pow_add, pow_mul, mul_pow]
  vector

private theorem C_via_F (i : ℕ) (e s : ℝ) : C i e s = s ^ i * (F i).sum (2 * e * s ^ 2) :=
  (C_eq i e s).trans (hasSum_term i e s).tsum_eq

theorem analyticAt_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ℕ) {e s : E → ℝ} {x : E} (he : AnalyticAt ℝ e x) (hs : AnalyticAt ℝ s x) :
    AnalyticAt ℝ (fun x => C i (e x) (s x)) x := by
  simp only [C_via_F]
  cd [he, hs, fun z => (F i).analyticOnNhd z (entire i z)]

theorem C_zero (i : ℕ) (e : ℝ) : C i e 0 = if i = 0 then 1 else 0 := by
  rw [C_eq, tsum_eq_single 0]
  · by_cases h : i = 0
    · simp [h]
    · simp [h, zero_pow h]
  · intro n hn
    rw [zero_pow (by omega), mul_zero, zero_div]

theorem C_scale (i : ℕ) (e a s : ℝ) :
    C i e (a * s) = a ^ i * C i (a ^ 2 * e) s := by
  rw [C_via_F, C_via_F, show 2 * e * (a * s) ^ 2 = 2 * (a ^ 2 * e) * s ^ 2 by vector,
    mul_pow, mul_assoc]

theorem C_rec (i : ℕ) (e s : ℝ) :
    C i e s = s ^ i / i.factorial + 2 * e * C (i + 2) e s := by
  rw [C_eq, C_eq, ← tsum_mul_left]
  refine (hasSum_term i e s).summable.tsum_eq_zero_add.trans ?_
  refine congrArg₂ (· + ·) (by simp [term]) (tsum_congr fun n => ?_)
  rw [term, show i + 2 * (n + 1) = i + 2 + 2 * n by omega, pow_succ]
  vector

theorem C_zero_energy (i : ℕ) (s : ℝ) :
    C i 0 s = s ^ i / i.factorial := by
  simpa using C_rec i 0 s

theorem C0_eq (e s : ℝ) : C 0 e s = 1 + 2 * e * C 2 e s := by
  simpa using C_rec 0 e s

theorem C1_eq (e s : ℝ) : C 1 e s = s + 2 * e * C 3 e s := by
  simpa using C_rec 1 e s

private theorem C_neg (i : ℕ) {e : ℝ} (he : e < 0) (s : ℝ) :
    C i e s =
      (∑' n : ℕ, (-1) ^ n * (Real.sqrt (-2 * e) * s) ^ (i + 2 * n) /
        ((i + 2 * n).factorial : ℝ)) / Real.sqrt (-2 * e) ^ i := by
  rw [show (-1 : ℝ) = 2 * (-1 / 2) by vector, ← C_eq,
    C_scale, show Real.sqrt (-2 * e) ^ 2 * (-1 / 2) = e by est [he],
    mul_div_cancel_left₀ _ (pow_ne_zero i (by est [he]))]

theorem C0_of_neg {e : ℝ} (he : e < 0) (s : ℝ) :
    C 0 e s = Real.cos (Real.sqrt (-2 * e) * s) := by
  simpa only [Real.cos_eq_tsum, pow_zero, zero_add, div_one] using C_neg 0 he s

theorem C1_of_neg {e : ℝ} (he : e < 0) (s : ℝ) :
    C 1 e s = Real.sin (Real.sqrt (-2 * e) * s) / Real.sqrt (-2 * e) := by
  simpa only [Real.sin_eq_tsum, pow_one, add_comm 1] using C_neg 1 he s

private theorem hasDerivAt_term (i : ℕ) (e : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (term (i + 1) e n) (term i e n s) s := by
  unfold term
  rw [show i + 1 + 2 * n = i + 2 * n + 1 by omega]
  cd
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  vector [show ((i + 2 * n + 1 : ℕ) : ℝ) ≠ 0 by positivity]

theorem hasDerivAt_C (i : ℕ) (e s : ℝ) :
    HasDerivAt (C (i + 1) e) (C i e s) s := by
  rw [funext (C_eq (i + 1) e), C_eq i]
  obtain ⟨r, hr⟩ := exists_gt ‖s‖
  have hs : s ∈ Metric.ball 0 r := by simpa using hr
  refine hasDerivAt_tsum_of_isPreconnected (g := term (i + 1) e) (g' := term i e)
    (hasSum_term i e r).summable.norm Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun _ _ _ => hasDerivAt_term ..) ?_ hs (hasSum_term (i + 1) e s).summable hs
  intro n t ht
  have ht : ‖t‖ < r := by simpa using ht
  simp only [term, norm_div, norm_mul, norm_pow]
  gcongr
  est [ht]

theorem hasDerivAt_C0 (e s : ℝ) :
    HasDerivAt (C 0 e) (2 * e * C 1 e s) s := by
  rw [funext (C0_eq e)]
  exact ((hasDerivAt_C 1 e s).const_mul (2 * e)).const_add _

theorem C1_sq (e s : ℝ) :
    C 1 e s ^ 2 = 2 * C 2 e s + 2 * e * C 2 e s ^ 2 := by
  have h t : HasDerivAt (fun t => C 1 e t ^ 2 - (2 * C 2 e t + 2 * e * C 2 e t ^ 2)) 0 t := by
    cd [hasDerivAt_C 0 e t, hasDerivAt_C 1 e t]
    vector [C0_eq e t]
  simpa [C_zero, sub_eq_zero] using is_const_of_deriv_eq_zero
    (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s 0

theorem C2_nonneg (e s : ℝ) : 0 ≤ C 2 e s := by
  rcases lt_or_ge e 0 with h | h
  · est [h, C1_sq e s]
  · rw [C_eq]
    refine tsum_nonneg fun n => ?_
    rw [pow_add, pow_mul]
    positivity

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
