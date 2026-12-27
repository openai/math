module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier

/-!
# Expand arbitrary tests against a central law
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

namespace Lift

open Matrix
open scoped BigOperators

variable {G : Type} [Group G] [Finite G]

lemma expand (μ : Law G) (hμ : μ.IsCentral) (f : G → ℂ) :
    μ.expect f = ∑ r : Irr G, r.coeff f * μ.expect r.char := by
  let := Fintype.ofFinite G
  have hf : f = fun g ↦ ∑ r : Irr G, (r.d : ℂ) • (r.fourier f * r.matrix g).trace :=
    funext fun g ↦ (Irr.inversion ..).symm
  conv_lhs => rw [hf, Law.expect_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he : μ.expect (fun g ↦ (r.fourier f * r.matrix g).trace) =
      (r.fourier f * μ.expect r.matrix).trace := by
    simp [Law.expect_eq, Matrix.mul_sum]
  rw [Law.expect_smul, he, Irr.expect_matrix _ hμ, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (NeZero.ne _),
    Irr.trace_fourier, mul_comm]

lemma trivial_coeff (f : G → ℂ) :
    (Law.uniform G).expect f = (1 : Irr G).coeff f := by
  let := Fintype.ofFinite G
  rw [Law.expect_uniform, Irr.coeff_apply, Complex.real_smul]
  simp

lemma sum_coeff (f : G → ℂ) (A : ℝ) (h : ∀ g, ‖f g‖ ≤ A) :
    ∑ r : Irr G, ‖r.coeff f‖ ≤ A * Nat.card G := by
  let := Fintype.ofFinite G
  rw [← Irr.sum_d_sq, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [Irr.coeff_eq_expect]
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 1)
  apply (RCLike.norm_expect_le (K := ℝ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro g _
  rw [norm_mul]
  exact mul_le_mul (h g)
    ((r.norm_char_le _).trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _))
    (norm_nonneg _) hA

end Lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
