module

public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog
public import Mathlib.Algebra.Module.PID
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Finite type modules over p-adic integers

Finite torsion, cardinalities and elementary divisors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP

open Function
open Module hiding Finite

variable (p : Nat.Primes)

abbrev tors (n : ℕ) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A] :=
  Submodule.torsionBy ℤ_[p] A ((p : ℤ_[p]) ^ n)

abbrev cyc (n : ℕ) := ℤ_[p] ⧸ (ℤ_[p] ∙ ((p : ℤ_[p]) ^ n))

variable (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

lemma cyc_card (n : ℕ) : Nat.card (cyc p n) = (p : ℕ)^n := by
  let e := RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n))
  have h := Nat.card_congr e.toEquiv
  rw [PadicInt.ker_toZModPow, Nat.card_zmod] at h
  exact h

lemma cyc_finite (n : ℕ) : Finite (cyc p n) :=
  Nat.finite_of_card_ne_zero (cyc_card p n ▸ (pow_ne_zero n p.2.ne_zero))

lemma cyc_alog (n : ℕ) : alog p (cyc p n) = n :=
  alog_of_card p (cyc_card ..)

lemma decomposition [Module.Finite ℤ_[p] A] (h : IsTorsion ℤ_[p] A) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ),
      Nonempty (A ≃ₗ[ℤ_[p]] (i : ι) → cyc p (d i)) := by
  obtain ⟨ι, i, q, hq, d, ⟨e⟩⟩ := equiv_directSum_of_isTorsion h
  refine ⟨ι, i, d, ⟨e.trans ((DirectSum.linearEquivFunOnFintype ..).trans
    (LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ ?_))⟩⟩
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsDiscreteValuationRing.associated_of_irreducible _ (hq j) PadicInt.irreducible_p).pow_pow

lemma finite_card_of_torsion [Module.Finite ℤ_[p] A] (h : IsTorsion ℤ_[p] A) :
    ∃ n, Nat.card A = (p : ℕ)^n := by
  obtain ⟨ι, i, d, ⟨e⟩⟩ := decomposition p A h
  refine ⟨∑ j, d j, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp only [cyc_card, Finset.prod_pow_eq_pow_sum]

lemma finite_of_torsion [Module.Finite ℤ_[p] A] (h : IsTorsion ℤ_[p] A) : Finite A := by
  obtain ⟨n, hn⟩ := finite_card_of_torsion p A h
  exact Nat.finite_of_card_ne_zero (by rw [hn]; exact pow_ne_zero _ p.2.ne_zero)

lemma splitting [Module.Finite ℤ_[p] A] : Nonempty
    (A ≃ₗ[ℤ_[p]] (Submodule.torsion ℤ_[p] A × (Fin (finrank ℤ_[p] A) → ℤ_[p]))) := by
  let S := Submodule.torsion ℤ_[p] A
  obtain ⟨f, hf⟩ := projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  exact ⟨(lequivProdOfRightSplitExact S.injective_subtype
    (by rw [S.range_subtype, S.ker_mkQ]) hf).symm.trans <| LinearEquiv.prodCongr
      (LinearEquiv.refl ..)
      (finBasisOfFinrankEq _ _ (finrank_quotient_eq_of_le_torsion le_rfl)).equivFun⟩

lemma isTorsion [Finite A] : IsTorsion ℤ_[p] A := by
  let := Fintype.ofFinite A
  intro x
  refine ⟨⟨Fintype.card A, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩, ?_⟩
  · exact_mod_cast Fintype.card_ne_zero
  · change (Fintype.card A : ℤ_[p]) • x = 0
    rw [Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero]

lemma finite_iff [Module.Finite ℤ_[p] A] : Finite A ↔ finrank ℤ_[p] A = 0 := by
  rw [finrank_eq_zero_iff_isTorsion]
  exact ⟨fun _ ↦ isTorsion p A, finite_of_torsion p A⟩

lemma card_eq [Finite A] : Nat.card A = (p : ℕ) ^ alog p A := by
  have : Module.Finite ℤ_[p] A := .of_finite
  obtain ⟨n, hn⟩ := finite_card_of_torsion p A (isTorsion p A)
  rw [alog_of_card p hn, hn]

lemma alog_zero_iff [Finite A] : alog p A = 0 ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ alog_unique p A⟩
  have hc : Nat.card A = 1 := by rw [card_eq p A, h, pow_zero]
  exact (Nat.card_eq_one_iff_unique.mp hc).1

instance [Module.Finite ℤ_[p] A] : Finite (Submodule.torsion ℤ_[p] A) :=
  finite_of_torsion p _ Submodule.torsion_isTorsion

variable {A}

lemma tors_le (n : ℕ) : tors p n A ≤ Submodule.torsion ℤ_[p] A := by
  intro x hx
  refine (Submodule.mem_torsion_iff x).mpr
    ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩,
      (Submodule.mem_torsionBy_iff _ x).mp hx⟩
  exact pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)

instance [Module.Finite ℤ_[p] A] (n : ℕ) : Finite (tors p n A) :=
  Finite.of_injective _ (Submodule.inclusion_injective (tors_le p n))

lemma pow_alog_smul [Finite A] (x : A) : ((p : ℤ_[p]) ^ alog p A) • x = 0 := by
  let := Fintype.ofFinite A
  rw [← Nat.cast_pow, ← card_eq p A, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul,
    card_nsmul_eq_zero]

lemma tors_of_le [Module.Finite ℤ_[p] A] {n : ℕ} (h : alog p (Submodule.torsion ℤ_[p] A) ≤ n) :
    tors p n A = Submodule.torsion ℤ_[p] A := by
  refine le_antisymm (tors_le p n) (fun x hx ↦ (Submodule.mem_torsionBy_iff _ x).mpr ?_)
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul]
  let y : Submodule.torsion ℤ_[p] A := ⟨x,hx⟩
  rw [show x = (y : A) from rfl, ← Submodule.coe_smul_of_tower, pow_alog_smul, Submodule.coe_zero,
    smul_zero]

lemma eventually_tors (A : Type*) [AddCommGroup A] [Module ℤ_[p] A] [Module.Finite ℤ_[p] A] :
    ∀ᶠ n in Filter.atTop, tors p n A = Submodule.torsion ℤ_[p] A :=
  (Filter.eventually_ge_atTop _).mono fun _ h ↦ tors_of_le p h

lemma alog_tors_torsion (n : ℕ) :
    alog p (tors p n (Submodule.torsion ℤ_[p] A)) = alog p (tors p n A) := by
  let S := Submodule.torsion ℤ_[p] A
  have h (x : S) : x ∈ tors p n S ↔ (x : A) ∈ tors p n A := by
    rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, ← S.subtype_injective.eq_iff]
    rfl
  exact alog_congr p
    { toFun := fun x ↦ ⟨x.val, (h _).mp x.prop⟩
      invFun := fun y ↦ ⟨⟨y.val, tors_le p n y.prop⟩, (h _).mpr y.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP
