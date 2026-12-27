module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Integral basis test
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Module NumberField Algebra

variable {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

lemma change_coeff (b : I → 𝓞 K) :
    Algebra.discr ℚ (fun i => (b i : K)) = (Algebra.discr ℤ b : ℚ) := by
  let f := algebraMap ℤ ℚ
  change _ = f (Algebra.discr ℤ b)
  rw [Algebra.discr_def, Algebra.discr_def, f.map_det]
  congr 1
  ext i j
  change _ = f (traceMatrix ℤ b i j)
  rw [traceMatrix_apply,traceMatrix_apply,traceForm_apply,traceForm_apply]
  exact trace_localization ℤ (nonZeroDivisors ℤ) (b i * b j)

/-- If no nonunit index is possible in the discriminant formula,
the given tuple is an integral basis. -/
public theorem integral_test (card : Fintype.card I = Module.finrank ℚ K)
    (v : I → K) (int : ∀ i, IsIntegral ℤ (v i))
    (test : ∀ m : ℤ,
      Algebra.discr ℚ v = ((m^2 * NumberField.discr K : ℤ) : ℚ) → IsUnit m) :
    ∃ b : Basis I ℤ (𝓞 K), ∀ i, (b i : K) = v i := by
  let w : I → 𝓞 K := fun i => ⟨v i,int i⟩
  let e : Basis I ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex <|
    Fintype.equivOfCardEq ((finrank_eq_card_basis (integralBasis K)).symm.trans card.symm)
  have u : IsUnit (e.det w) := test _ <| (change_coeff w).trans (by
    have h := discr_of_matrix_vecMul e (e.toMatrix w)
    rw [e.toMatrix_map_vecMul, NumberField.discr_eq_discr] at h
    rw [e.det_apply, h])
  obtain ⟨i,s⟩ := e.is_basis_iff_det.mpr u
  exact ⟨Basis.mk i s.ge, fun j => by rw [Basis.mk_apply]; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
