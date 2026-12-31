module

public import OAI.NumberTheory.Langlands.EulerData.Spectrum
public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.Analysis.Langlands.SchwartzNorm
import OAI.Analysis.Langlands.AngularSchwartzTransform
import OAI.Analysis.Langlands.WindowSum

/-!
# Summability consequences of spectral counting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData.HasSpectrum

open Analysis.Langlands

open Complex MerUnits
open scoped SchwartzMap ContDiff

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b : ℝ → ℕ}
    (h : D.HasSpectrum m b)

include h

lemma m_summable_rpow {a : ℝ} (ha : 1 < a) :
    Summable (fun t ↦ (m t : ℝ) * (1 + |t|) ^ (-a)) := by
  obtain ⟨_, h⟩ := h.m_count
  exact summable_of_window (t := id) ha (fun _ ↦ by positivity) h

lemma m_summable_schwartz (f : 𝓢(ℝ, ℂ)) :
    Summable (fun t ↦ (m t : ℂ) * f t) := by
  apply ((h.m_summable_rpow one_lt_two).mul_right (2^2 * schwartzBound 2 f)).of_norm_bounded
  intro t
  rw [norm_mul, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_neg (by positivity), Real.rpow_two, le_inv_mul_iff₀ (by positivity)]
  simpa using one_add_le_schwartzBound (le_refl 2) (Nat.zero_le _) f t

lemma m_summable (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun t ↦ (m t : ℂ) * angFT f t) :=
  h.m_summable_schwartz (angFTCLM (hc.toSchwartzMap hf))

variable {R : Type*} [NormedRing R]

lemma b_summable (f : ℝ → R) : Summable (fun t ↦ (b t : R) * f t) := by
  apply summable_of_hasFiniteSupport (h.b_finite.subset _)
  intro t ht
  exact fun hb ↦ ht (by simp [hb])

omit h in
private lemma line_sum {r : ℝ} {f : ℂ → R} {u : R}
    (hf : HasSum (fun t : ℝ ↦ f ⟨r,t⟩) u) :
    HasSum (fun z : ℂ ↦ if z.re = r then f z else 0) u := by
  have hi : Function.Injective (fun t : ℝ ↦ Complex.mk r t) :=
    fun _ _ e ↦ congrArg im e
  apply (hi.hasSum_iff _).mp
  · simpa only [Function.comp_def, ↓reduceIte] using hf
  · rintro ⟨x,y⟩ hxy
    exact ite_eq_right (fun e ↦ hxy ⟨y, by change x = r at e; subst x; rfl⟩)

/-- Reassemble a sum over the divisor from a sum over the middle spectrum. -/
lemma signed_sum {f : ℂ → R} {u : R} (hf : HasSum (fun t ↦ (m t : R) * f ⟨1/2,t⟩) u) :
    HasSum (fun z ↦ (signedSpectrum m b z : R) * f z)
      (u - ∑' t, (b t : R) * (f ⟨0,-t⟩ + f ⟨1,-t⟩)) := by
  have hm := line_sum (r := 1/2) (f := fun z ↦ (m z.im : R) * f z) hf
  have hb (r : ℝ) := h.b_summable (fun t ↦ f ⟨r,-t⟩)
  simp only [mul_add]
  rw [(hb 0).tsum_add (hb 1)]
  have hb' (r : ℝ) : HasSum (fun z : ℂ ↦ if z.re = r then (b (-z.im) : R) * f z else 0)
      (∑' t, (b t : R) * f ⟨r,-t⟩) := by
    apply line_sum
    apply (Equiv.neg ℝ).hasSum_iff.mp
    simpa [Function.comp_def] using (hb r).hasSum
  apply (hm.sub ((hb' 0).add (hb' 1))).congr_fun
  intro z
  by_cases h₀ : z.re = 0
  · norm_num [signedSpectrum, h₀]
  by_cases h₁ : z.re = 1
  · norm_num [signedSpectrum, h₁]
  simp [signedSpectrum, h₀, h₁]

lemma goodCount : GoodCount (signedSpectrum m b) := by
  intro a ha
  let f (z : ℂ) := (1 + ‖z‖) ^ (-a)
  have hm : Summable (fun t ↦ (m t : ℝ) * f ⟨1/2,t⟩) := by
    refine (h.m_summable_rpow ha).of_nonneg_of_le (fun _ ↦ by unfold f; positivity) ?_
    intro t
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (abs_im_le_norm ⟨1/2,t⟩) _) (by linarith)
  apply (h.signed_sum hm.hasSum).summable.norm.congr
  intro z
  rw [norm_mul, Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f z)]
  rfl

lemma trace_hasSum (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasSum (fun z ↦ (signedSpectrum m b z : ℂ) * laplace f (z - 1/2)) (-D.trace f) := by
  have hm : HasSum (fun t ↦ (m t : ℂ) * laplace f (⟨1/2,t⟩ - 1/2))
      (∑' t, (m t : ℂ) * angFT f t) := by
    refine (h.m_summable f hf hc).hasSum.congr_fun fun t ↦ ?_
    rw [angFT, show (⟨1/2,t⟩ : ℂ) - 1/2 = I * t by apply Complex.ext <;> simp]
  have h₀ (t : ℝ) : (⟨0,-t⟩ : ℂ) - 1/2 = -1/2 - I * t := by apply Complex.ext <;> norm_num
  have h₁ (t : ℝ) : (⟨1,-t⟩ : ℂ) - 1/2 = 1/2 - I * t := by apply Complex.ext <;> norm_num
  rw [h.trace f hf hc, neg_sub]
  simpa only [h₀, h₁] using h.signed_sum (f := fun z ↦ laplace f (z - 1/2)) hm

end OAI.NumberTheory.Langlands.EulerData.HasSpectrum
