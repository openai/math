module

public import OAI.NumberTheory.Langlands.CFT.Invariant
import Mathlib.Data.ZMod.QuotientGroup

/-! Constructing an invariant isomorphism using a generator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

/-- Multiplicative notation for `QZ.frac`. -/
abbrev mfrac (n : ℕ) : Multiplicative QZ := Multiplicative.ofAdd (QZ.frac n)

theorem order_mfrac {n : ℕ} (hn : n ≠ 0) : orderOf (mfrac n) = n :=
  QZ.addOrderOf_frac n hn

theorem pow_mfrac (n : ℕ) : mfrac n ^ n = 1 :=
  congrArg Multiplicative.ofAdd (QZ.nsmul_frac n)

theorem exists_invariant_gen {A : Type*} [Group A] {n : ℕ} (hn : n ≠ 0)
    (hc : Nat.card A ∣ n) (u : A) (hu : orderOf u = n) :
    ∃ I, IsInvariant n I ∧ invGen n I = u := by
  have hd : n ∣ Nat.card A := by rw [← hu, ← Nat.card_zpowers]; exact Subgroup.card_subgroup_dvd_card _
  have he := Nat.dvd_antisymm hc hd
  have : Finite A := Nat.finite_of_card_ne_zero (he ▸ hn)
  have ht : Subgroup.zpowers u = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hu, he])
  have all (a : A) : a ∈ Subgroup.zpowers u := by rw [ht]; trivial
  choose k hk using fun a => Subgroup.mem_zpowers_iff.mp (all a)
  let J (a : A) := mfrac n ^ k a
  have iff_pow (i j : ℤ) : mfrac n ^ i = mfrac n ^ j ↔ u ^ i = u ^ j := by
    rw [← div_eq_one, div_eq_mul_inv, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, order_mfrac hn,
      ← div_eq_one (a := u ^ i), div_eq_mul_inv, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, hu]
  let I := MonoidHom.mk' J (fun a b => by
    unfold J
    rw [← zpow_add, iff_pow, hk, zpow_add, hk, hk])
  have hI : IsInvariant n I := by
    rw [← he]
    apply IsInvariant.of_injective
    intro a b h
    have h' := (iff_pow (k a) (k b)).mp h
    rwa [hk, hk] at h'
  refine ⟨I, hI, hI.injective ?_⟩
  rw [hI.invGen_spec]
  exact (zpow_one (mfrac n)).symm.trans ((iff_pow 1 (k u)).mpr (by rw [zpow_one, hk]))

end OAI.NumberTheory.Langlands.CFT
