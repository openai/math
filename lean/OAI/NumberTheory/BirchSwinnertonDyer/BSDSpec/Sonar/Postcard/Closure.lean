module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# The normal closure over ℚ and its discriminant
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open NumberField Module

section

variable {K : Type} [Field K] [NumberField K] [Places K]
  (L : Ext K) [NumberField L] [Places L]

theorem inertia_iff (w : FPlace L) :
    (w.below K).inertia ≤ (restr L).ker ↔ w.ramificationIdx K = 1 := by
  obtain ⟨a, ha⟩ := (w.below K).exists_over (w := w) rfl
  rw [restr_ker, ← GalAbs.quotient_ker_val, GalAbs.quotient_ker_eq _ a,
    (w.below K).inertia_le_ker_iff a, ha]

end

section

variable (K L : Type) [Field K] [Field L] [Algebra K L]

local notation "Ω" => AlgebraicClosure K

private def perm : Galois K →* Equiv.Perm (L →ₐ[K] Ω) where
  toFun σ := {
    toFun := fun a ↦ σ.toAlgHom.comp a
    invFun := fun a ↦ σ.symm.toAlgHom.comp a
    left_inv := fun _ ↦ AlgHom.ext fun _ ↦ σ.symm_apply_apply _
    right_inv := fun _ ↦ AlgHom.ext fun _ ↦ σ.apply_symm_apply _ }
  map_one' := Equiv.ext fun _ ↦ AlgHom.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ AlgHom.ext fun _ ↦ rfl

private lemma mem_perm (σ) :
    perm K L σ = 1 ↔ ∀ a : L →ₐ[K] Ω, σ ∈ a.fieldRange.fixingSubgroup := by
  simp only [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro e a _ ⟨x, rfl⟩
    exact congrArg (fun g ↦ (g a) x) e
  · intro h
    exact Equiv.ext fun a ↦ AlgHom.ext fun x ↦ h a _ ⟨x, rfl⟩

variable [NumberField K] [NumberField L]

private lemma perm_lc : IsLocallyConstant (perm K L) := by
  let U := ⋂ a : L →ₐ[K] Ω, (a.fieldRange.fixingSubgroup : Set (Galois K))
  have hu : IsOpen U := isOpen_iInter_of_finite fun a ↦
    (InfiniteGalois.isOpen_iff_finite a.fieldRange).mpr
      a.equivFieldRange.toLinearEquiv.finiteDimensional
  have he (σ) : σ ∈ U ↔ perm K L σ = 1 := Set.mem_iInter.trans (mem_perm K L σ).symm
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  exact ⟨_, hu.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id),
    show x⁻¹ * x ∈ U by rw [he, inv_mul_cancel, map_one],
    fun y hy ↦ (perm K L).eq_iff.mpr ((he _).mp hy)⟩

/-- The Galois action on embeddings cuts out a finite extension.
It cannot have ramification at a place with all lifts unramified. -/
private lemma closure_aux [Places K] [Places L] :
    ∃ N : Ext K,
      Nonempty (L →ₐ[K] N) ∧
      finrank K N ≤ (finrank K L).factorial ∧
      ∀ v : FPlace K, (∀ w : FPlace L, w.below K = v → w.ramificationIdx K = 1) →
        v.inertia ≤ (restr N).ker := by
  classical
  obtain ⟨N, e, card⟩ := restr_of_lc _ (perm_lc K L)
  refine ⟨N, ?_, ?_, fun v h ↦ ?_⟩
  · let a : L →ₐ[K] Ω := IsAlgClosed.lift
    refine ⟨a.codRestrict N.1.toSubalgebra (fun x ↦ ?_)⟩
    change a x ∈ N.1
    rw [← InfiniteGalois.fixedField_fixingSubgroup N.1,
      IntermediateField.mem_fixedField_iff, ← restr_ker, e]
    intro σ hσ
    exact congrArg (fun g ↦ (g a) x) (show perm K L σ = 1 from hσ)
  · rw [← IsGalois.card_aut_eq_finrank, card]
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, AlgHom.card]
  · rw [e]
    intro σ hσ
    apply (mem_perm K L σ).mpr
    intro a
    exact ((v.inertia_le_fixingSubgroup_iff a).mpr (h _ (v.below_over a))) hσ

end

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem closure_clear {S d} {L} (hf : Family (standard K) S d L) :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra L N) (_ : IsGalois ℚ N),
      finrank ℚ N ≤ (finrank ℚ K * d).factorial ∧
      ∀ p : Nat.Primes, ¬ (p : ℤ) ∣ discr K → (∀ v ∈ S, (v : FPlace K).p ≠ p) →
        ¬ (p : ℤ) ∣ discr N := by
  have := NumberField.of_module_finite K L
  let := Places.canonical L
  obtain ⟨N, ⟨j⟩, card, h⟩ := closure_aux ℚ L
  have := NumberField.of_module_finite ℚ N
  let := Places.canonical N
  refine ⟨N, inferInstance, inferInstance, j.toRingHom.toAlgebra, N.isGalois, card.trans ?_,
    fun p hp hS ↦ (not_dvd_discr_iff_ramificationIdx _ _).mpr fun w hw ↦ ?_⟩
  · rw [← finrank_mul_finrank ℚ K L, ← IsGalois.card_aut_eq_finrank K L]
    exact Nat.factorial_le (Nat.mul_le_mul_left _ hf.2)
  apply (inertia_iff N w).mp
  apply h
  intro u hu
  have hu' : (u.below K).p = p := by
    rw [u.p_below K, ← u.p_below ℚ, hu]
    exact (w.p_below ℚ).trans hw
  rw [u.ramificationIdx_tower ℚ K, (u.below K).ramificationIdx_eq_one_of_not_dvd_discr (hu' ▸ hp),
    one_mul, ← inertia_iff]
  exact fun σ hσ ↦ hf.1 _ (fun hm ↦ hS _ hm hu') σ hσ

theorem discr_bound (N : Type) [Field N] [NumberField N] [IsGalois ℚ N]
    {d R : ℕ} (hd : finrank ℚ N ≤ d) (hr : 0 < R)
    (hp : ∀ p : Nat.Primes, (p : ℤ) ∣ discr N → p.val ∣ R) :
    (discr N).natAbs ≤ (d * R) ^ d := by
  have hd0 := finrank_pos (R := ℚ) (M := N)
  have := hd0.trans_le hd
  refine (Nat.le_of_dvd (by positivity) (natAbs_discr_dvd_pow N R hp)).trans ?_
  gcongr
  exact mul_pos this hr

theorem family_discr_bound {S : Finset (FPlace K)} {d : ℕ} {L : Ext K} [NumberField L]
    (hf : Family (standard K) S d L) :
    let n := finrank ℚ K * d
    let R := (discr K).natAbs * ∏ v ∈ S, v.p.val
    (discr L).natAbs ≤ (n.factorial * R) ^ n.factorial := by
  obtain ⟨N, _, _, _, _, hd, hp⟩ := closure_clear hf
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero N))
    (Int.natAbs_dvd_natAbs.mpr (discr_dvd_discr L N))).trans (discr_bound N hd ?_ ?_)
  · exact mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K)) (Finset.prod_pos fun v _ ↦ v.p.prop.pos)
  · intro p h
    by_cases hK : (p : ℤ) ∣ discr K
    · exact dvd_mul_of_dvd_left (by simpa using Int.natAbs_dvd_natAbs.mpr hK) _
    by_contra hbad
    refine hp p hK (fun v hv e ↦ hbad (dvd_mul_of_dvd_right ?_ _)) h
    rw [← e]
    exact Finset.dvd_prod_of_mem _ hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
