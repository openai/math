module

public import OAI.NumberTheory.Langlands.EulerData.StripSpectrum
public import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra
public import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Explicit clearing factor and finite L divisor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped ComplexConjugate

open MerUnits

variable {K : Type} [Field K] [NumberField K] {ι : Type} {m : ι → ℕ}
  {b : ℝ → ℕ} {D : EulerData K}

/-- Characteristic polynomial with finite roots `lam`, multiplicities `m`,
and optional scaling `c`. -/
def finitePoly (hm : (Function.support m).Finite) (lam : ι → ℂ) (c : ℂˣ) : MerUnits :=
  ∏ i ∈ hm.toFinset, (const c⁻¹ * X.translate (-lam i)) ^ m i

lemma finitePoly_entire (hm : (Function.support m).Finite) (lam : ι → ℂ) (c : ℂˣ) :
    (finitePoly hm lam c).EntireOrderOne :=
  entireOrderOne_prod (fun _ _ ↦
    ((entireOrderOne_const _).mul (entireOrderOne_X.translate _)).pow _)

lemma finitePoly_apply (hm : (Function.support m).Finite) (lam : ι → ℂ) (c : ℂˣ) (s : ℂ) :
    finitePoly hm lam c s = ∏ i ∈ hm.toFinset, ((s - lam i) / c)^m i := by
  rw [finitePoly, prod_apply]
  · simp [const_mul_apply, -map_inv, sub_eq_add_neg, div_eq_inv_mul]
  · intro i _
    simp only [ord_pow, ord_mul, ord_const, ord_translate, ord_X]
    split <;> simp

/-- The degree-zero or degree-two polynomial. -/
def edgePoly (hb : (Function.support b).Finite) (r : ℝ) (c : ℂˣ) : MerUnits :=
  finitePoly hb (edgePoint r) c

lemma ord_edgePoly (hb : (Function.support b).Finite) (r : ℝ) (c : ℂˣ) (s : ℂ) :
    (edgePoly hb r c).ord s = edge b r s := by
  simp only [edgePoly, finitePoly, ord_prod, ord_pow, ord_mul, ord_const, ord_translate, ord_X]
  simp_rw [← sub_eq_add_neg, sub_eq_zero, zero_add]
  rw [Finset.sum_eq_single (-s.im)]
  · have he : s = edgePoint r (-s.im) ↔ s.re = r := by simp [Complex.ext_iff]
    simp only [edge, he]
    split <;> simp
  · intro t _ ht
    rw [ite_eq_right, mul_zero]
    rintro rfl
    simp at ht
  · intro ht
    simp at ht
    simp [ht]

def pairPoly (hb : (Function.support b).Finite) (c : ℂˣ) : MerUnits :=
  edgePoly hb 0 c * edgePoly hb 1 c

lemma ord_pairPoly (hb : (Function.support b).Finite) (c : ℂˣ) (s : ℂ) :
    (pairPoly hb c).ord s = edge b 0 s + (edge b 1 s : ℤ) := by
  simp [pairPoly, ord_edgePoly]

lemma pairPoly_apply (hb : (Function.support b).Finite) (c : ℂˣ) (s : ℂ) :
    pairPoly hb c s =
      ∏ t ∈ hb.toFinset, (((s + I*t) / c) * ((s-1 + I*t) / c))^b t := by
  have hp (r : ℝ) : 0 ≤ (edgePoly hb r c).ord s := by rw [ord_edgePoly]; positivity
  rw [pairPoly, mul_apply (hp _) (hp _), edgePoly, edgePoly,
    finitePoly_apply, finitePoly_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t _ ↦ ?_)
  rw [← mul_pow]
  unfold edgePoint
  push_cast
  ring_nf

lemma pairPoly_one_apply (hb : (Function.support b).Finite) (s : ℂ) :
    pairPoly hb 1 s = ∏ᶠ t, ((s + I*t) * (s-1 + I*t))^b t := by
  simp only [pairPoly_apply, Units.val_one, div_one]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro t ht
  simpa using (show b t ≠ 0 by
    intro e
    exact ht (by simp [e]))

lemma pairPoly_entire (hb : (Function.support b).Finite) (c : ℂˣ) :
    (pairPoly hb c).EntireOrderOne :=
  (finitePoly_entire ..).mul (finitePoly_entire ..)

namespace AnalyticLaw

lemma clear_strip {n : ℂ → ℕ} (h : D.AnalyticLaw (stripSigned n b))
    (hb : (Function.support b).Finite) (c : ℂˣ) :
    (pairPoly hb c * D.completedCentered).EntireOrderOne := by
  apply h.cleared_centered _ (pairPoly_entire ..)
  intro s
  rw [ord_pairPoly, stripSigned_eq]
  omega

lemma clear {n : ℝ → ℕ} (h : D.AnalyticLaw (signedSpectrum n b))
    (hb : (Function.support b).Finite) (c : ℂˣ) :
    (pairPoly hb c * D.completedCentered).EntireOrderOne := by
  rw [← stripSigned_middle] at h
  exact h.clear_strip hb c

open Classical in
lemma ord_finite {d : ℂ → ℤ} (h : D.AnalyticLaw d) (s : ℂ) :
    D.L.ord s = d s + (D.shifts.countP (fun μ ↦ ∃ n : ℕ, s + μ = -(2 * n)) : ℤ) := by
  rw [← h.ord, ord_completed, archFactor, ord_ofShifts]
  ring

end AnalyticLaw
end OAI.NumberTheory.Langlands.EulerData
