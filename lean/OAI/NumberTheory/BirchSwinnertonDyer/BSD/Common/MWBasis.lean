module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Mordell–Weil bases

Elementary algebra of bases modulo torsion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Module Submodule
open scoped TensorProduct nonZeroDivisors

-- Mitigate semireducible diamond for ℤ-module structure on quotients:
-- prefer module instance via quotient to generic via additive group.
attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

variable {ι κ M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A family in an abelian group whose image modulo torsion forms a basis. -/
def IsMWBasis (P : ι → M) : Prop :=
  ∃ b : Basis ι ℤ (M ⧸ torsion ℤ M), ∀ i, b i = (torsion ℤ M).mkQ (P i)

namespace IsMWBasis

variable {P : ι → M}

/-- The basis modulo torsion attached to a Mordell–Weil basis. -/
def basis (h : IsMWBasis P) : Basis ι ℤ (M ⧸ torsion ℤ M) := h.choose

theorem basis_apply (h : IsMWBasis P) (i : ι) : h.basis i = (torsion ℤ M).mkQ (P i) :=
  h.choose_spec i

theorem comp_equiv (h : IsMWBasis P) (e : κ ≃ ι) : IsMWBasis (P ∘ e) :=
  ⟨h.basis.reindex e.symm, fun i => by simp [basis_apply]⟩

end IsMWBasis

theorem finite_torsion (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    Finite (torsion ℤ M) :=
  finite_of_fg_torsion _ torsion_isTorsion

theorem exists_isMWBasis (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    ∃ P : Fin (finrank ℤ M) → M, IsMWBasis P := by
  let b := finBasisOfFinrankEq ℤ (M ⧸ torsion ℤ M)
    (finrank_quotient_eq_of_le_torsion le_rfl)
  choose P hP using fun i => (torsion ℤ M).mkQ_surjective (b i)
  exact ⟨P, b, fun i => (hP i).symm⟩

theorem IsMWBasis.finrank_eq {P : ι → M} (h : IsMWBasis P) :
    finrank ℤ M = Nat.card ι :=
  (finrank_quotient_eq_of_le_torsion le_rfl).symm.trans
    (finrank_eq_nat_card_basis h.basis)

theorem mem_torsion_equiv (e : M ≃+ N) (x : M) :
    e x ∈ torsion ℤ N ↔ x ∈ torsion ℤ M := by
  simp only [mem_torsion_iff, Submonoid.smul_def, ← map_zsmul, AddEquiv.map_eq_zero_iff]

theorem card_torsion_eq (e : M ≃+ N) :
    Nat.card (torsion ℤ M) = Nat.card (torsion ℤ N) :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => (mem_torsion_equiv e x).symm)

theorem IsMWBasis.map {P : ι → M} (h : IsMWBasis P) (e : M ≃+ N) :
    IsMWBasis (e ∘ P) := by
  let e' : M ≃ₗ[ℤ] N := e.toIntLinearEquiv
  have he : (torsion ℤ M).map e'.toLinearMap = torsion ℤ N := by
    rw [map_equiv_eq_comap_symm]
    exact le_antisymm (fun y => (mem_torsion_equiv e.symm y).mp)
      (fun y => (mem_torsion_equiv e.symm y).mpr)
  refine ⟨h.basis.map (Submodule.Quotient.equiv _ _ e' he), fun i => ?_⟩
  rw [Basis.map_apply, h.basis_apply]
  rfl

section baseChange

variable (S : Type*) [CommRing S] [Algebra ℚ S]

theorem tmul_of_torsion (s : S) {x : M} (hx : x ∈ torsion ℤ M) : s ⊗ₜ[ℤ] x = 0 := by
  obtain ⟨⟨n, hn⟩, e⟩ := (mem_torsion_iff x).mp hx
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
  change n • x = 0 at e
  rw [← smul_inv_smul₀ hn' s, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul, e,
      TensorProduct.tmul_zero]

theorem bijective_baseChange_quotient_torsion :
    Function.Bijective ((torsion ℤ M).mkQ.baseChange S) := by
  refine ⟨?_, LinearMap.baseChange_surjective _ (mkQ_surjective _)⟩
  intro x y h
  obtain ⟨z, hz⟩ := (lTensor_exact S (LinearMap.exact_subtype_mkQ (torsion ℤ M))
    (mkQ_surjective _) (x - y)).mp (by rw [map_sub]; exact sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  rw [← hz]
  clear hz
  induction z with
  | tmul s t => rw [LinearMap.lTensor_tmul]; exact tmul_of_torsion _ s t.property
  | add z z' hz hz' => rw [map_add, hz, hz', add_zero]

/-- Base change is insensitive to quotienting by torsion. -/
def baseChangeQuotientTorsionEquiv :
    (S ⊗[ℤ] M) ≃ₗ[S] S ⊗[ℤ] (M ⧸ torsion ℤ M) :=
  LinearEquiv.ofBijective _ (bijective_baseChange_quotient_torsion S)

theorem baseChangeQuotientTorsionEquiv_tmul (s : S) (x : M) :
    baseChangeQuotientTorsionEquiv S (s ⊗ₜ x) = s ⊗ₜ (torsion ℤ M).mkQ x :=
  LinearMap.baseChange_tmul (torsion ℤ M).mkQ s x

variable {P : ι → M}

/-- Base change a Mordell–Weil basis to a basis over a ℚ-algebra. -/
def IsMWBasis.baseChange (h : IsMWBasis P) : Basis ι S (S ⊗[ℤ] M) :=
  (h.basis.baseChange S).map (baseChangeQuotientTorsionEquiv S).symm

@[simp] theorem IsMWBasis.baseChange_apply (h : IsMWBasis P) (i : ι) :
    h.baseChange S i = (1 : S) ⊗ₜ P i := by
  apply (baseChangeQuotientTorsionEquiv S).injective
  rw [IsMWBasis.baseChange, Basis.map_apply, LinearEquiv.apply_symm_apply,
    baseChangeQuotientTorsionEquiv_tmul, Basis.baseChange_apply, h.basis_apply]

theorem finrank_baseChange_int [Module.Finite ℤ M] [Nontrivial S] :
    finrank S (S ⊗[ℤ] M) = finrank ℤ M := by
  obtain ⟨P, h⟩ := exists_isMWBasis M
  rw [finrank_eq_nat_card_basis (h.baseChange S), Nat.card_fin]

end baseChange

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
