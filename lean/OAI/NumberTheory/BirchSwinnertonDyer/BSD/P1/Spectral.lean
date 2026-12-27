module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
import Mathlib.Analysis.Calculus.FDeriv.Star


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

section

variable {G : Type} [Group G] [Finite G]
variable (r : Irr G) (f g : G → ℝ → ℝ)

/-- On the diagonal `g=f` this is $H_ρ(s)$. -/
def weilH (s : ℂ) : ℂ :=
  (fourier r f s * (fourier r g (1 - conj s))ᴴ).trace

lemma weilH_center (y : ℝ) : weilH r f f (center y) =
    ↑(‖fourier r f (center y)‖ ^ 2 : ℝ) := by
  simp only [weilH, conj_center, one_sub_center, neg_neg, trace_mul_conjTranspose]

lemma weilH_reflect (s : ℂ) : weilH r f g (1 - conj s) = conj (weilH r g f s) := by
  simp only [weilH, map_sub, map_one, starRingEnd_self_apply, sub_sub_cancel]
  rw [starRingEnd_apply (Matrix.trace _),
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma weilH_differentiable_of (hf : Differentiable ℂ (fourier r f))
    (hg : Differentiable ℂ (fourier r g)) :
    Differentiable ℂ (weilH r f g) := by
  have h : Differentiable ℂ (fun s : ℂ => (fourier r g (1 - conj s))ᴴ) := by
    have h' := hg.comp (differentiable_const (1 : ℂ) |>.sub differentiable_id)
    intro s
    have hs := (h' (star s)).star_star
    rw [star_star] at hs
    exact hs
  exact (Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.differentiable.comp (hf.mul h)

lemma weilH_bound_of
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖fourier r f z‖ ≤ C / (1 + |z.im|))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖fourier r g z‖ ≤ C / (1 + |z.im|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖weilH r f g z‖ ≤ C / (1 + |z.im|)^2 := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨B*A, by positivity, fun z hz ↦ (norm_trace_mul_conjTranspose_le ..).trans ?_⟩
  rw [sq, ← div_mul_div_comm]
  refine mul_le_mul ?_ (hf z hz) (norm_nonneg _) (by positivity)
  simpa using hg (1-conj z) (by simp; constructor <;> linarith [hz.1,hz.2])

end

variable (r : Irr Gal(K/ℚ)) (f g : Gal(K/ℚ) → ℝ → ℝ)

def weilSum : ℂ := ∑' s : ℂ, (signedOrder r s : ℂ) * weilH r f g s

variable (K) in
def weil : ℝ := (∑ r : Irr Gal(K/ℚ), weilSum r f f).re / 2

lemma signedOrder_mul_summable {H : ℂ → ℂ}
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖H z‖ ≤ C / (1 + |z.im|)^2) :
    Summable (fun z => (signedOrder r z : ℂ) * H z) := by
  obtain ⟨C,_,hb⟩ := hb
  refine ((signedOrder_summable r).mul_right C).of_norm_bounded (fun z ↦ ?_)
  by_cases hz : signedOrder r z = 0
  · simp [hz]
  obtain ⟨h0,h1⟩ := inStrip_of_signedOrder_ne_zero hz
  rw [norm_mul, Complex.norm_intCast, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb z ⟨by linarith, by linarith⟩) (abs_nonneg _)

lemma weilSum_conj : weilSum r f g = conj (weilSum r g f) := by
  let e := Function.Involutive.toPerm (fun s : ℂ => 1 - conj s) (by intro s; simp)
  rw [weilSum, weilSum, Complex.conj_tsum, ← e.tsum_eq]
  refine tsum_congr fun s ↦ ?_
  rw [show e s = 1 - conj s from rfl, weilH_reflect, signedOrder_reflect,
    map_mul, map_intCast]

variable (K) in
lemma ofReal_weil :
    (weil K f : ℂ) = (∑ r : Irr Gal(K/ℚ), weilSum r f f) / 2 := by
  rw [weil, Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 1
  rw [← Complex.conj_eq_iff_re, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ (weilSum_conj r f f).symm

variable (K) in
lemma weil_of_location
    (hloc : ∀ (r : Irr Gal(K/ℚ)) (s : ℂ), signedOrder r s ≠ 0 → s.re = 1 / 2) :
    weil K f = (∑ r : Irr Gal(K/ℚ), ∑' y : ℝ, (signedOrder r (center y) : ℝ) *
      ‖fourier r f (center y)‖ ^ 2) / 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_weil, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [weilSum, Complex.ofReal_tsum, ← center_injective.tsum_eq]
  · exact tsum_congr fun y ↦ by rw [weilH_center, Complex.ofReal_mul, Complex.ofReal_intCast]
  · intro s hs
    exact ⟨s.im, center_im_eq (hloc r s (fun h ↦ hs (by simp [h])))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
