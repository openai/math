/-
Compare Mathlib.NumberTheory.NumberField.House.
The simp only proof fragment.

Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import OAI.NumberTheory.Beal.Residue.Norm

import Mathlib.NumberTheory.NumberField.House

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open NumberField Module Real Filter

variable (K : Type) [Field K] [NumberField K]

/-- For large enough `d`, switching between sup norm on embeddings and
sup norm on integral coordinates costs at most `exp d`. -/
theorem sweep_basis : ∀ᶠ d in atTop, ∃ b : Basis (K →+* ℂ) ℤ (𝓞 K),
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ (x : 𝓞 K) r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  obtain ⟨c,hc⟩ : ∃ c, ∀ (x : 𝓞 K) i, |(b.equivFun x i : ℝ)| ≤ c * house (x : K) := by
    -- Conversion as in Mathlib.NumberTheory.NumberField.House
    have h := house.basis_repr_norm_le_const_mul_house K
    simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm, integralBasis_repr_apply,
      eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h
    simp only [b, Basis.equivFun_apply, Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    exact ⟨_,h⟩
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop c),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (ModO.repConstant b))] with d hd hd'
  refine ⟨b,fun x r h i => ?_, fun x r h σ => ?_⟩
  · have hx : house (x : K) ≤ exp r := (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr h
    rw [add_comm, exp_add]
    exact (hc x i).trans (mul_le_mul hd hx (house_nonneg _) (exp_pos _).le)
  · rw [add_comm, exp_add]
    exact (ModO.norm_le b x σ (exp_pos _).le h).trans
      (mul_le_mul_of_nonneg_right hd' (exp_pos _).le)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
