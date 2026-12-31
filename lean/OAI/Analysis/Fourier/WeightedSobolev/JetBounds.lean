module

public import OAI.Analysis.Fourier.WeightedSobolev.Imports
public import OAI.Analysis.Calculus.JetBounds.Definition
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Bridges between jet bounds and Sobolev spaces -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped ContDiff

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {w : Weight}

variable (E) in
private theorem iteratedPartialDeriv_bound :
    ∃ C > 0, ∀ (is : List (Fin 3)) {w : Weight}, is.length + 2 ≤ w.order →
      ∀ (f : HartleySpace w E) (x), ‖iteratedPartialDeriv is f x‖ ≤ C * ‖f‖ := by
  let L := toBoundedContinuous (w := .polynomial 2) (E := E)
  refine ⟨‖L‖ + 1, by positivity, fun is => ?_⟩
  induction is using List.reverseRecOn with
  | nil =>
    intro w h f x
    have hw : Weight.polynomial 2 ≤ w := Weight.polynomial_le h
    rw [iteratedPartialDeriv_nil, ← coe_toWeight hw f]
    refine (norm_apply_le le_rfl _ _).trans ((L.le_opNorm _).trans ?_)
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_toWeight_le hw f)
      (norm_nonneg _) (by positivity)
  | append_singleton is i ih =>
    intro w h f x
    simp only [List.length_append, List.length_singleton] at h
    let v := Weight.polynomial (is.length + 2)
    have hw : v.up 1 ≤ w := Weight.polynomial_le h
    have h₁ : 1 + 2 ≤ w.order := by omega
    have hc : ContDiff ℝ 1 f := by simpa using contDiff h₁ f
    rw [iteratedPartialDeriv_append, iteratedPartialDeriv_cons,
      iteratedPartialDeriv_nil, ← funext (partialDeriv_apply hw i hc)]
    exact (ih le_rfl _ _).trans
      (mul_le_mul_of_nonneg_left (norm_partialDeriv_le hw i f) (by positivity))

variable (E) in
/-- Embedding into jet bounds (unit radius), losing two orders. -/
public theorem jetOn_bound {k : ℕ} (h : k + 2 ≤ w.order) :
    ∃ C > 0, ∀ f : HartleySpace w E, JetBoundOn k 1 1 f univ (C * ‖f‖) := by
  obtain ⟨D, hD, hd⟩ := iteratedPartialDeriv_bound E
  refine ⟨(k + 1) * (3 ^ k * D), by positivity, fun f x _ => ?_⟩
  have hc := (contDiff h f).contDiffAt (x := x)
  rw [mul_assoc, mul_assoc]
  refine jetAt_unit hc fun i hi => ?_
  apply (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv _ (hc.of_le (Nat.cast_le.mpr hi))).trans
  refine (Finset.sum_le_card_nsmul _ _ (D * ‖f‖) ?_).trans ?_
  · intro is his
    exact hd is (by rw [mem_pdLists.mp his]; omega) f x
  · have : (3 : ℝ) ^ i ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hi
    simpa using mul_le_mul_of_nonneg_right this (mul_nonneg hD.le (norm_nonneg f))

variable {k : ℕ} {f : R3 → E} {M : R3 → ℝ}

/-- An L² jet majorant implies Sobolev membership. -/
public theorem memSob_of_jetNorm (hf : ∀ x, JetBoundAt k 1 1 f x (M x)) (hM : MemLp M 2 volume) :
    MemSob (.polynomial k) f := by
  have sm := contDiff_iff_contDiffAt.mpr fun x => (hf x).smooth
  refine (memSob_polynomial_iff sm).mpr fun is hle => ?_
  have h : ContDiff ℝ 0 (iteratedPartialDeriv is f) := contDiff_iteratedPartialDeriv sm _ (by simpa)
  refine hM.of_le_mul (c := is.length.factorial) h.continuous.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf x).nonneg, mul_comm]
  exact (norm_iteratedPartialDeriv_le is ((hf x).smooth.of_le (Nat.cast_le.mpr hle))).trans
    ((hf x).iter_unit hle)

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
