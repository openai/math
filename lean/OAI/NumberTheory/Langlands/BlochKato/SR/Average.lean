module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination

/-!
# Sampling and trace calculus

Paper 9 SR §52. The density for averaging log precision is
proportional to `θ` on `[-B,0]`. The trace, the integral against
θ of minus the derivative, can be written without any derivatives:
it is the drop from the left endpoint to the `tip`, a probability
mean over `[-1,0]`. We only need its relation to finite differences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Set

def θ (s : ℝ) : ℝ := min 1 (s ^ 8)

/-- Unnormalized integral on [-B,0]. -/
def arθ (B : ℝ) (f : ℝ → ℝ) : ℝ := ∫ s in -B..0, θ s * f s

def thetaMass (B : ℝ) : ℝ := ∫ s in -B..0, θ s

def avg (B : ℝ) (f : ℝ → ℝ) : ℝ := arθ B f / thetaMass B

def tip (f : ℝ → ℝ) : ℝ := ∫ s in (-1:ℝ)..0, (-(8 * s ^ 7)) * f s

/-- Unnormalized trace without factor 2, i.e. drop integrated against θ. -/
def dropAt (B : ℝ) (f : ℝ → ℝ) : ℝ := f (-B) - tip f

variable {B : ℝ} {f g : ℝ → ℝ}
variable {X : Type*} [TopologicalSpace X]

theorem θ_nonneg (s : ℝ) : 0 ≤ θ s := le_min zero_le_one (by positivity)

theorem continuous_θ : Continuous θ := continuous_const.min (continuous_id.pow 8)

theorem θ_left {s : ℝ} (h : s ≤ -1) : θ s = 1 := by
  apply min_eq_left
  rw [show s ^ 8 = (-s)^8 by ring]
  simpa using pow_le_pow_left₀ zero_le_one (show 1 ≤ -s by linarith) 8

theorem θ_right {s : ℝ} (h : s ∈ Icc (-1) 0) : θ s = s ^ 8 := by
  apply min_eq_right
  rw [show s ^ 8 = (-s)^8 by ring]
  simpa using pow_le_pow_left₀ (neg_nonneg.mpr h.2) (neg_le.mp h.1) 8

theorem thetaMass_pos (hB : 1 ≤ B) : 0 < thetaMass B := by
  unfold thetaMass
  apply intervalIntegral.integral_pos (by linarith) continuous_θ.continuousOn
    (fun s _ => θ_nonneg s)
  exact ⟨-B, ⟨le_rfl, by linarith⟩, by rw [θ_left (by linarith)]; norm_num⟩

theorem continuous_arθ {F : X → ℝ → ℝ} (h : Continuous fun p : X × ℝ ↦ F p.1 p.2) :
    Continuous (fun x ↦ arθ B (F x)) := by
  unfold arθ
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_θ.comp continuous_snd).mul h

open intervalIntegral

theorem arθ_const (c : ℝ) : arθ B (fun _ ↦ c) = thetaMass B * c := integral_mul_const _ _

theorem arθ_mul (c : ℝ) : arθ B (fun s ↦ c * f s) = c * arθ B f := by
  unfold arθ
  simp_rw [mul_left_comm _ c, integral_const_mul]

theorem arθ_add (hf : Continuous f) (hg : Continuous g) :
    arθ B (fun s ↦ f s + g s) = arθ B f + arθ B g := by
  unfold arθ
  simp_rw [mul_add]
  exact integral_add ((continuous_θ.mul hf).intervalIntegrable _ _)
    ((continuous_θ.mul hg).intervalIntegrable _ _)

theorem arθ_sub (hf : Continuous f) (hg : Continuous g) :
    arθ B (fun s ↦ f s - g s) = arθ B f - arθ B g := by
  unfold arθ
  simp_rw [mul_sub]
  exact integral_sub ((continuous_θ.mul hf).intervalIntegrable _ _)
    ((continuous_θ.mul hg).intervalIntegrable _ _)

theorem arθ_le (hB : 1 ≤ B) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (-B) 0, f s ≤ g s) : arθ B f ≤ arθ B g :=
  integral_mono_on (by linarith) ((continuous_θ.mul hf).intervalIntegrable _ _)
    ((continuous_θ.mul hg).intervalIntegrable _ _)
    fun s hs => mul_le_mul_of_nonneg_left (h s hs) (θ_nonneg s)

theorem continuous_avg {F : X → ℝ → ℝ} (h : Continuous fun p : X × ℝ ↦ F p.1 p.2) :
    Continuous (fun x ↦ avg B (F x)) :=
  (continuous_arθ h).div_const _

theorem avg_const (hB : 1 ≤ B) (c : ℝ) : avg B (fun _ ↦ c) = c := by
  rw [avg, arθ_const, mul_div_cancel_left₀ _ (thetaMass_pos hB).ne']

theorem avg_mul (c : ℝ) : avg B (fun s ↦ c * f s) = c * avg B f := by
  unfold avg
  rw [arθ_mul, mul_div_assoc]

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg B (fun s ↦ f s + g s) = avg B f + avg B g := by
  unfold avg
  rw [arθ_add hf hg, add_div]

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg B (fun s ↦ f s - g s) = avg B f - avg B g := by
  unfold avg
  rw [arθ_sub hf hg, sub_div]

theorem avg_le (hB : 1 ≤ B) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (-B) 0, f s ≤ g s) : avg B f ≤ avg B g :=
  (div_le_div_iff_of_pos_right (thetaMass_pos hB)).mpr (arθ_le hB hf hg h)

theorem le_avg (hB : 1 ≤ B) (hf : Continuous f) {a : ℝ}
    (h : ∀ s ∈ Icc (-B) 0, a ≤ f s) : a ≤ avg B f :=
  (avg_const hB _).ge.trans (avg_le hB continuous_const hf h)

theorem avg_le_const (hB : 1 ≤ B) (hf : Continuous f) {a : ℝ}
    (h : ∀ s ∈ Icc (-B) 0, f s ≤ a) : avg B f ≤ a :=
  (avg_le hB hf continuous_const h).trans (avg_const hB _).le

theorem continuous_tip {F : X → ℝ → ℝ} (h : Continuous fun p : X × ℝ ↦ F p.1 p.2) :
    Continuous (fun x ↦ tip (F x)) := by
  unfold tip
  apply continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_snd.pow 7).const_mul _).neg.mul h

private theorem tipCont : Continuous (fun s : ℝ ↦ -(8 * s ^ 7)) := by fun_prop

theorem tip_mul (c : ℝ) : tip (fun s ↦ c * f s) = c * tip f := by
  unfold tip
  simp_rw [mul_left_comm _ c, integral_const_mul]

theorem tip_add (hf : Continuous f) (hg : Continuous g) :
    tip (fun s ↦ f s + g s) = tip f + tip g := by
  unfold tip
  simp_rw [mul_add]
  exact integral_add ((tipCont.mul hf).intervalIntegrable _ _)
    ((tipCont.mul hg).intervalIntegrable _ _)

theorem tip_sub (hf : Continuous f) (hg : Continuous g) :
    tip (fun s ↦ f s - g s) = tip f - tip g := by
  unfold tip
  simp_rw [mul_sub]
  exact integral_sub ((tipCont.mul hf).intervalIntegrable _ _)
    ((tipCont.mul hg).intervalIntegrable _ _)

theorem tip_le (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (-1) 0, f s ≤ g s) : tip f ≤ tip g := by
  refine integral_mono_on (by norm_num) ((tipCont.mul hf).intervalIntegrable _ _)
    ((tipCont.mul hg).intervalIntegrable _ _) (fun s hs => mul_le_mul_of_nonneg_left (h s hs) ?_)
  have : 0 ≤ -s := neg_nonneg.mpr hs.2
  change 0 ≤ -(8 * s ^ 7)
  rw [show -(8 * s ^ 7) = 8 * (-s)^7 by ring]
  positivity

theorem arθ_split (hB : 1 ≤ B) (hf : Continuous f) :
    arθ B f = (∫ s in -B..(-1), f s) + ∫ s in (-1:ℝ)..0, s ^ 8 * f s := by
  rw [arθ, ← integral_add_adjacent_intervals (f := fun s ↦ θ s * f s)
    ((continuous_θ.mul hf).intervalIntegrable (-B) (-1))
    ((continuous_θ.mul hf).intervalIntegrable _ _)]
  congr 1
  · apply integral_congr
    rw [uIcc_of_le (neg_le_neg hB)]
    intro s hs
    simp only [θ_left hs.2, one_mul]
  · apply integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro s hs
    simp only [θ_right hs]

theorem arθ_deriv (hB : 1 ≤ B) (hf : Continuous f)
    (h : ∀ s, HasDerivAt g (f s) s) :
    arθ B f = tip g - g (-B) := by
  rw [arθ_split hB hf,
    integral_eq_sub_of_hasDerivAt (fun s _ => h s) (hf.intervalIntegrable _ _),
    integral_mul_deriv_eq_deriv_mul (u' := fun s ↦ 8 * s ^ 7)
      _ (fun s _ => h s) _ (hf.intervalIntegrable _ _)]
  · simp only [tip, neg_mul, integral_neg]
    ring
  · intro s _
    simpa using hasDerivAt_pow 8 s
  · exact (continuous_const.mul (continuous_id.pow 7)).intervalIntegrable _ _

theorem tip_const (c : ℝ) : tip (fun _ ↦ c) = c := by
  have h := arθ_deriv (B := 1) le_rfl continuous_const (fun s => hasDerivAt_const s c)
  rw [arθ_const, mul_zero] at h
  exact sub_eq_zero.mp h.symm

theorem dropAt_nonneg (hB : 1 ≤ B) (hf : Continuous f) (ha : Antitone f) :
    0 ≤ dropAt B f :=
  sub_nonneg.mpr ((tip_le hf continuous_const (fun _ hs =>
    ha ((neg_le_neg hB).trans hs.1))).trans (tip_const _).le)

/-- Bound in one direction, shifting both endpoints backwards or forwards. -/
theorem arθ_shift (hB : 1 ≤ B) (hf : Continuous f) (ha : Antitone f)
    (d : ℝ) :
    arθ B f + d * (tip (fun s ↦ f (s+d)) - f (-B)) ≤
      arθ B (fun s ↦ f (s+d)) := by
  let F (s : ℝ) := ∫ x in (0:ℝ)..s, f x
  let g (s : ℝ) := F (s+d) - F s
  have hF (s : ℝ) : HasDerivAt F (f s) s :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hg (s : ℝ) : HasDerivAt g (f (s+d) - f s) s := by
    have h := ((hF _).comp s ((hasDerivAt_id' s).add_const d)).sub (hF s)
    rw [mul_one] at h
    exact h

  have upper (s t : ℝ) : F t - F s ≤ (t - s) * f s := by
    unfold F
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s t),
      add_sub_cancel_left]
    rw [← smul_eq_mul, ← integral_const]
    rcases le_total s t with h | h
    · exact integral_mono_on h (hf.intervalIntegrable _ _) intervalIntegrable_const
        fun _ hx => ha hx.1
    · rw [integral_symm, integral_symm t, neg_le_neg_iff]
      exact integral_mono_on h intervalIntegrable_const (hf.intervalIntegrable _ _)
        fun _ hx => ha hx.2
  have hshift : Continuous (fun s ↦ f (s+d)) := by fun_prop
  have low : d * tip (fun s ↦ f (s+d)) ≤ tip g := by
    rw [← tip_mul]
    apply tip_le (hshift.const_mul _) (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt)
    intro s _
    dsimp [g]
    linear_combination upper (s+d) s
  have high : g (-B) ≤ d * f (-B) := by
    unfold g
    linear_combination upper (-B) (-B+d)
  rw [add_comm, ← le_sub_iff_add_le, ← arθ_sub hshift hf,
      arθ_deriv (f := fun s ↦ f (s+d) - f s) hB (hshift.sub hf) hg, mul_sub]
  exact sub_le_sub low high

theorem avg_shift (hB : 1 ≤ B) (hf : Continuous f) (ha : Antitone f) (d : ℝ) :
    avg B f - d * ((f (-B) - tip (fun s ↦ f (s+d))) / thetaMass B)
      ≤ avg B (fun s ↦ f (s+d)) := by
  unfold avg
  rw [← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ (thetaMass_pos hB).le
  linear_combination arθ_shift hB hf ha d

end OAI.NumberTheory.Langlands.BlochKato.SR
