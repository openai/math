module

public import OAI.NumberTheory.Langlands.EN.Pixels.PixelsFiber
public import OAI.NumberTheory.Langlands.EN.SwapBound
import OAI.NumberTheory.Langlands.EN.Pixels.PixelsGood
import OAI.NumberTheory.Langlands.EN.PixelMap.Pasting.PixelsPaste
import OAI.MeasureTheory.Langlands.Dense
import OAI.NumberTheory.Langlands.EntropySplit
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Localizing swap bounds -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K}

namespace PixelMap

variable {P : PixelMap G μ H}

def AESwapBound (P : PixelMap G μ H) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)),
    ∀ᵐ ω ∂μ, dist (P.image (splitProj x) ω) (P.image x ω) ≤
      2 * dist (P.image (push (swapFirst A B) (x ⊗ₑ x)) ω) (P.image (x ⊗ₑ x) ω)

private theorem Pasting.ae_le_of_integral_le (hp : P.Pasting)
    {A} (f g : State G A → Ω → ℝ)
    (hf : ∀ x, Integrable (f x) μ) (hg : ∀ x, Integrable (g x) μ)
    (hi : ∀ x, (∫ ω, f x ω ∂μ) ≤ ∫ ω, g x ω ∂μ)
    (hz : ∀ ω, f 0 ω = 0 ∧ g 0 ω = 0)
    (hl : ∀ x y, ∀ᵐ ω ∂μ, P.image x ω = P.image y ω →
      f x ω = f y ω ∧ g x ω = g y ω)
    (x) : ∀ᵐ ω ∂μ, f x ω ≤ g x ω := by
  refine ae_le_of_forall_setIntegral_le (hf x) (hg x) fun s hs _ => ?_
  obtain ⟨z,h⟩ := hp hs x 0
  have he : ∀ᵐ ω ∂μ, f z ω = s.indicator (f x) ω ∧ g z ω = s.indicator (g x) ω := by
    filter_upwards [h, hl z x, hl z 0] with ω h hx h₀
    by_cases b : ω ∈ s
    · simpa only [Set.indicator_of_mem b] using hx (h.1 b)
    · simpa only [Set.indicator_of_notMem b, (hz ω).1, (hz ω).2] using h₀ (h.2 b)
  rw [← integral_indicator hs, ← integral_indicator hs,
    ← integral_congr_ae (he.mono fun _ h => h.1), ← integral_congr_ae (he.mono fun _ h => h.2)]
  exact hi z

theorem Pasting.aeSwapBound (hp : P.Pasting) (hs : SwapBound G) : P.AESwapBound := by
  intro A B x
  let f (x : State G (A.prod B)) ω := dist (P.image (splitProj x) ω) (P.image x ω) ^ 2
  let g (x : State G (A.prod B)) ω :=
    2^2 * dist (P.image (push (swapFirst A B) (x ⊗ₑ x)) ω) (P.image (x ⊗ₑ x) ω) ^ 2
  suffices h : ∀ᵐ ω ∂μ, f x ω ≤ g x ω by
    filter_upwards [h] with ω h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact h
  refine hp.ae_le_of_integral_le f g (fun _ => P.integrable_dist_sq ..)
    (fun _ => (P.integrable_dist_sq ..).const_mul _) ?_ ?_ ?_ x
  · intro y
    unfold f g
    rw [integral_const_mul, P.integral_dist_sq, P.integral_dist_sq, ← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg (swapBound_iff.mp hs y) 2
  · intro ; simp [f, g]
  · intro x y
    filter_upwards [hp.nearest x (split y).1 (split y).2, hp.nearest y (split x).1 (split x).2,
      P.ae_push (swapFirst A B) (x ⊗ₑ x), P.ae_push (swapFirst A B) (y ⊗ₑ y),
      P.ae_tens x x, P.ae_tens y y] with ω hx hy px py tx ty h
    constructor
    · rw [h] at hx
      unfold f
      rw [dist_comm, h, dist_comm (P.image (splitProj y) _)]
      exact congrArg (· ^ 2) (le_antisymm hx hy)
    · unfold g
      rw [px, py, tx, ty, h]

theorem AESwapBound.swapBound (h : P.AESwapBound) : SwapBound G := by
  rw [swapBound_iff]
  intro A B x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← P.integral_dist_sq, ← P.integral_dist_sq, ← integral_const_mul]
  refine integral_mono_ae (P.integrable_dist_sq ..) ((P.integrable_dist_sq ..).const_mul _) ?_
  filter_upwards [h x] with ω h
  simpa only [mul_pow] using pow_le_pow_left₀ dist_nonneg h 2

end PixelMap

namespace Pixels

open MeasureTheory.Langlands

variable [TopologicalSpace Ω] [μ.IsOpenPosMeasure] (P : Pixels G μ H)

theorem swap_fiber (hn : P.Nearest) (hs : P.AESwapBound) (ω) : SwapBound (P.fiber ω) := by
  rw [swapBound_iff]
  intro A B x
  refine by_dense (P.dense_eval ω _) (isClosed_le (by fun_prop) (by fun_prop)) ?_ x
  rintro _ ⟨x,hx,rfl⟩
  change P.Reg x at hx
  obtain ⟨hf,hs'⟩ := hn.reg_split hx
  have hxx := hx.tens hx
  have hpx : P.Reg (splitProj x) := hf.tens hs'
  have he : splitProj (P.eval ω x) = P.eval ω (splitProj x) := by
    rw [splitProj, P.eval_split hn ω hx]
    exact (P.eval_tens ω hf hs').symm
  rw [he, ← P.eval_tens ω hx hx, ← P.eval_push ω _ hxx,
    P.dist_eval ω hpx hx, P.dist_eval ω (hxx.push _) hxx]
  exact by_ae μ (isClosed_le (P.continuous_dist hpx hx)
    (continuous_const.mul (P.continuous_dist (hxx.push _) hxx))) (hs x) ω

end Pixels

end OAI.NumberTheory.Langlands.EN
