module

public import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Law
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Fourier analysis on a finite group

Inversion, Plancherel, and the Fourier transform of a class function.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Matrix
open scoped ComplexConjugate RepNotation BigOperators

namespace BSD.Common.Irr

variable {G : Type} [Group G]

section

variable [Fintype G] (r : Irr G)

lemma fourier_eq_expect (f : G → ℂ) :
    r.fourier f = 𝔼 g, f g • r.matrix g⁻¹ := by
  rw [fourier_apply, Nat.card_eq_fintype_card, Finset.expect, Finset.card_univ]
  conv_rhs => rw [← algebraMap_smul ℂ]
  congr 1
  simp

lemma coeff_eq_expect (f : G → ℂ) :
    r.coeff f = 𝔼 g, f g * r.char g⁻¹ := by
  rw [coeff_apply, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card, div_eq_inv_mul]

lemma trace_fourier_mul_matrix (f : G → ℂ) (g : G) :
    (r.fourier f * r.matrix g).trace = 𝔼 x, f x * r.char (x⁻¹ * g) := by
  simp [fourier_apply, Finset.sum_mul, ← map_mul, Fintype.expect_eq_sum_div_card,
    Nat.card_eq_fintype_card, div_eq_inv_mul]

/-- Formula for pairing with the Fourier matrix. -/
lemma trace_mul_fourier_conjTranspose (A : r.Mat) (h : G → ℂ) :
    (A * (r.fourier h)ᴴ).trace = 𝔼 g, (A * r.matrix g).trace * conj (h g) := by
  simp [fourier_apply, matrix_inv, conjTranspose_sum, Finset.mul_sum, Fintype.expect_eq_sum_div_card,
    Nat.card_eq_fintype_card, div_eq_inv_mul, mul_comm]

end

section

variable [Finite G]

lemma trace_fourier (r : Irr G) (f : G → ℂ) :
    (r.fourier f).trace = r.coeff f := by
  let := Fintype.ofFinite G
  simpa [coeff_eq_expect] using r.trace_fourier_mul_matrix f 1

/-- Fourier inversion. -/
theorem inversion (f : G → ℂ) (g : G) :
    ∑ r : Irr G, (r.d : ℂ) * (r.fourier f * r.matrix g).trace = f g := by
  classical
  let := Fintype.ofFinite G
  simp_rw [trace_fourier_mul_matrix, Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  simp_rw [mul_left_comm _ (f _), ← Finset.mul_sum, sum_d_mul_char]
  rw [Fintype.expect_eq_sum_div_card]
  simp [inv_mul_eq_one, ← Nat.card_eq_fintype_card, NeZero.ne]

theorem fourier_injective {f h : G → ℂ} (he : ∀ r : Irr G, r.fourier f = r.fourier h) :
    f = h := by
  funext g
  rw [← inversion f, ← inversion h]
  simp_rw [he]

/-- The joint Fourier transform is a linear equivalence onto all families of matrices. -/
def fourierEquiv : (G → ℂ) ≃ₗ[ℂ] (∀ r : Irr G, r.Mat) :=
  LinearEquiv.ofBijective (LinearMap.pi fourier) <| by
    have hi : Function.Injective (LinearMap.pi (fourier (G := G))) :=
      fun _ _ h => fourier_injective (congrFun h)
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    let := Fintype.ofFinite G
    simp [Mat, Module.finrank_pi_fintype, Module.finrank_matrix, ← sq,
      sum_d_sq, Nat.card_eq_fintype_card]

@[simp] lemma fourierEquiv_apply (f : G → ℂ) (r : Irr G) :
    fourierEquiv f r = r.fourier f := rfl

lemma fourierEquiv_symm_apply (A : ∀ r : Irr G, r.Mat) (g : G) :
    fourierEquiv.symm A g = ∑ r : Irr G, (r.d : ℂ) * (A r * r.matrix g).trace := by
  rw [← inversion (fourierEquiv.symm A)]
  simp_rw [← fourierEquiv_apply, LinearEquiv.apply_symm_apply]

end

/-- Plancherel formula. -/
theorem plancherel [Fintype G] (f h : G → ℂ) :
    ∑ r : Irr G, (r.d : ℂ) * (r.fourier f * (r.fourier h)ᴴ).trace =
      𝔼 g, f g * conj (h g) := by
  simp_rw [trace_mul_fourier_conjTranspose, Finset.mul_expect, ← mul_assoc]
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.sum_mul, inversion]

variable [Finite G] (r : Irr G)

/-- Pairing is conjugated upon conjugating the character and both inputs. -/
theorem star_pairing (f h : G → ℂ) :
    (((star r).fourier (fun g => conj (f g))) *
      ((star r).fourier (fun g => conj (h g)))ᴴ).trace =
      conj ((r.fourier f * (r.fourier h)ᴴ).trace) := by
  let := Fintype.ofFinite G
  simp [trace_mul_fourier_conjTranspose, trace_fourier_mul_matrix,
    Fintype.expect_eq_sum_div_card]

lemma fourier_mul_left (f : G → ℂ) (x : G) :
    r.fourier (fun g => f (x * g)) = r.fourier f * r.matrix x := by
  let := Fintype.ofFinite G
  rw [fourier_eq_expect, fourier_eq_expect, Finset.expect_mul]
  apply Fintype.expect_equiv (Equiv.mulLeft x)
  simp [← map_mul]

lemma fourier_mul_right (f : G → ℂ) (x : G) :
    r.fourier (fun g => f (g * x)) = r.matrix x * r.fourier f := by
  let := Fintype.ofFinite G
  rw [fourier_eq_expect, fourier_eq_expect, Finset.mul_expect]
  apply Fintype.expect_equiv (Equiv.mulRight x)
  simp [← map_mul]

/-- Schur's lemma, with the scalar obtained by taking trace. -/
lemma schur (A : r.Mat) (h : ∀ g, A * r.matrix g = r.matrix g * A) :
    A = (A.trace / r.d) • 1 := by
  let T : r.rep →ᵣ r.rep := .ofLinearMap A.toLin' fun g v => by
    change A *ᵥ r.matrix g *ᵥ v = r.matrix g *ᵥ A *ᵥ v
    rw [mulVec_mulVec, mulVec_mulVec, h]
  obtain ⟨z, hz⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  have he : A = z • 1 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_smul, map_one]
    exact congrArg Representation.IntertwiningMap.toLinearMap hz.symm
  rw [he]
  simp [NeZero.ne]

theorem fourier_central {f : G → ℂ}
    (hf : ∀ x g, f (x * g * x⁻¹) = f g) :
    r.fourier f = (r.coeff f / r.d) • 1 := by
  rw [← trace_fourier]
  apply schur
  intro x
  rw [← fourier_mul_left, ← fourier_mul_right]
  congr 1
  funext g
  simpa [mul_assoc] using hf x (g * x)

theorem expect_matrix {μ : Law G} (hμ : μ.IsCentral) :
    μ.expect r.matrix = (μ.expect r.char / r.d) • 1 := by
  let := Fintype.ofFinite G
  have ht : (μ.expect r.matrix).trace = μ.expect r.char := by
    simp [Law.expect_eq]
  rw [← ht]
  apply schur
  intro x
  rw [Law.expect_eq, Finset.sum_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (MulAut.conj x).toEquiv
  simp [← map_mul, hμ x]

lemma mem_unitaryGroup (g : G) : r.matrix g ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← matrix_inv,
    ← map_mul, mul_inv_cancel, map_one]

lemma norm_matrix_le (g : G) (i j : Fin r.d) : ‖r.matrix g i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (r.mem_unitaryGroup g) _ _

lemma norm_char_le (g : G) : ‖r.char g‖ ≤ r.d := by
  rw [← trace_matrix, Matrix.trace]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun i _ => r.norm_matrix_le g i i).trans (by simp)

open scoped ComplexOrder in
lemma matrix_eq_one_iff (g : G) : r.matrix g = 1 ↔ r.char g = r.d := by
  constructor
  · intro h; rw [← trace_matrix, h]; simp
  · intro h
    rw [← sub_eq_zero, ← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
    simp [mul_sub, sub_mul, ← matrix_inv, ← map_mul, char_inv, h]

@[simp] lemma one_matrix (g : G) : (1 : Irr G).matrix g = 1 := by
  simp [matrix_eq_one_iff]


lemma fourier_conj_inv (f : G → ℂ) :
    r.fourier (fun g => conj (f g⁻¹)) = (r.fourier f)ᴴ := by
  let := Fintype.ofFinite G
  simp only [fourier_apply, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv G)
  simp [← matrix_inv]

lemma char_conj (x g : G) : r.char (x * g * x⁻¹) = r.char g := by
  rw [← character_rep]
  exact Representation.char_conj ..

lemma fourier_char (s : Irr G) [Decidable (r = s)] :
    r.fourier s.char = if r = s then (r.d : ℂ)⁻¹ • 1 else 0 := by
  rw [fourier_central _ s.char_conj, coeff_char]
  by_cases h : s = r <;> simp [h]
  simp [Ne.symm h]

theorem central_inversion {f : G → ℂ} (hf : ∀ x g, f (x * g * x⁻¹) = f g) (g : G) :
    ∑ r : Irr G, r.coeff f * r.char g = f g := by
  refine Eq.trans ?_ (inversion f g)
  apply Finset.sum_congr rfl
  intro r _
  rw [fourier_central _ hf, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul,
    trace_matrix, ← mul_assoc, mul_div_cancel₀ _ (NeZero.ne _)]

lemma fourier_single (x : G) (y : ℂ) [DecidableEq G] :
    r.fourier (fun g => if g = x then y else 0) =
      (y / Nat.card G) • r.matrix x⁻¹ := by
  let := Fintype.ofFinite G
  simp [fourier_apply, div_eq_inv_mul, mul_smul]

lemma fourier_trace [DecidableEq (Irr G)] (A : r.Mat) :
    fourierEquiv (fun g => (A * r.matrix g).trace) =
      Pi.single r ((r.d : ℂ)⁻¹ • A) := by
  apply fourierEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext g
  rw [fourierEquiv_symm_apply, Finset.sum_eq_single r]
  · simp [NeZero.ne]
  · intro s _ hs
    simp [hs]
  · simp

lemma fourier_entry [DecidableEq (Irr G)] (i j : Fin r.d) :
    fourierEquiv (fun g => r.matrix g i j) =
      Pi.single r (Matrix.single j i (r.d : ℂ)⁻¹) := by
  simpa [trace_single_mul] using r.fourier_trace (Matrix.single j i 1)

end BSD.Common.Irr

end OAI.NumberTheory.BirchSwinnertonDyer
