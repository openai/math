module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PreludePack
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Discriminant
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Splitting coordinates for archimedean and p-adic carriers

Use a doubled integral basis. At infinity this implements formal
complexification. At p use two copies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Ports

open Matrix Module NumberField

variable (E : Type) [Field E] [NumberField E]

abbrev IDX := Module.Free.ChooseBasisIndex ℤ (𝓞 E)

abbrev Color := Fin 2 × IDX E

variable {E} {S : Type} [Fintype S]

private theorem split_basis {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (σ : S ≃ (E →ₐ[ℚ] k)) :
    ∃ b : Basis (IDX E) k (S → k), ∀ j s, b j s = σ s (integralBasis E j) := by
  classical
  have c : Fintype.card S = finrank ℚ E := (Fintype.card_congr σ).trans (by simp)
  have : Nonempty S := Fintype.card_pos_iff.mp (c.symm ▸ Module.finrank_pos)
  let e : S ≃ IDX E := Fintype.equivOfCardEq (c.trans (finrank_eq_card_basis (integralBasis E)))
  let b := (integralBasis E).reindex e.symm
  let M := Algebra.embeddingsMatrixReindex ℚ k b σ
  have hd : M.det ^ 2 ≠ 0 :=
    (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ k b σ) ▸
      (map_ne_zero (algebraMap ℚ k)).mpr (Algebra.discr_not_zero_of_basis ℚ b)
  have hl : LinearIndependent k M.row :=
    linearIndependent_rows_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (by aesop)))
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank hl (by simp)).reindex e, ?_⟩
  intro j s
  rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  change σ s (b (e.symm j)) = _
  simp [b]

def integerMatrix (x : 𝓞 E) : Matrix (Color E) (Color E) ℤ :=
  let b := RingOfIntegers.basis E
  of fun i j => if i.1 = j.1 then b.repr (x * b j.2) i.2 else 0

section

variable {R k : Type} [Field R] [Field k] [Algebra R k] [DecidableEq (Color E)]

def Captures (b : Basis (Color E) R (S → k)) (σ : S → E →+* k) : Prop :=
  ∀ x : 𝓞 E, Algebra.leftMulMatrix b (fun s => σ s x) = (integerMatrix x).map Int.cast

omit [Fintype S] in
private theorem captures (b : Basis (Color E) R (S → k))
    (σ : S → E →+* k) (w : Fin 2 → S → k)
    (hb : ∀ a j s, b (a,j) s = σ s (integralBasis E j) * w a s) :
    Captures b σ := by
  intro x
  let y s := σ s x
  have e (a j) : y * b (a,j) = ∑ i : Color E, (integerMatrix x i (a,j) : R) • b i := by
    simp only [integerMatrix, Fintype.sum_prod_type, of_apply, apply_ite Int.cast,
      Int.cast_zero, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    funext s
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, hb, y, ← mul_assoc,
      integralBasis_apply, Int.cast_smul_eq_zsmul, ← smul_mul_assoc, ← Finset.sum_mul]
    congr 1
    let τ := (σ s).comp (algebraMap (𝓞 E) E)
    change τ x * τ _ = ∑ i, _ • τ _
    rw [← map_mul]
    simp_rw [← map_zsmul, ← map_sum, Basis.sum_repr]
  ext i ⟨a,j⟩
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr (y * b (a,j)) i = _
  rw [e, Basis.repr_sum_self]
  rfl

end

variable [DecidableEq (Color E)]

theorem arch_basis (σ : S ≃ (E →ₐ[ℚ] ℂ)) :
    ∃ b : Basis (Color E) ℝ (S → ℂ),
      Captures b (fun s => (σ s).toRingHom) ∧
      ∀ a j s, b (a,j) s = σ s (integralBasis E j) * Complex.basisOneI a := by
  obtain ⟨v,hv⟩ := split_basis σ
  let b := Complex.basisOneI.smulTower v
  have h a j s : b (a,j) s = σ s (integralBasis E j) * Complex.basisOneI a := by
    unfold b
    rw [Basis.smulTower_apply, Pi.smul_apply, smul_eq_mul, hv, mul_comm]
  exact ⟨b,captures _ _ (fun a _ => Complex.basisOneI a) h,h⟩

theorem arch (σ : S ≃ (E →ₐ[ℚ] ℂ)) :
    ∃ b : Basis (Color E) ℝ (S → ℂ), Captures b (fun s => (σ s).toRingHom) := by
  obtain ⟨b,hb,_⟩ := arch_basis σ
  exact ⟨b,hb⟩

theorem padic {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (σ : S ≃ (E →ₐ[ℚ] k)) :
    ∃ b : Basis (Color E) k (Fin 2 × S → k), Captures b (fun t => (σ t.2).toRingHom) := by
  obtain ⟨v,hv⟩ := split_basis σ
  refine ⟨((Pi.basis (fun _ : Fin 2 => v)).reindex (Equiv.sigmaEquivProd _ _)).map
    (LinearEquiv.curry k k _ _).symm, captures _ _ (fun a t => if t.1 = a then 1 else 0) ?_⟩
  rintro a j ⟨c,s⟩
  rw [Basis.map_apply, Basis.reindex_apply, Pi.basis_apply]
  change Pi.single (M := fun _ : Fin 2 => S → k) a (v j) c s =
    σ s (integralBasis E j) * if c = a then 1 else 0
  by_cases h : c = a
  · simp [h, hv]
  · simp [h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Ports
