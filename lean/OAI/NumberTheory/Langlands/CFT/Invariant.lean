module

public import OAI.NumberTheory.Langlands.QZ
import Mathlib.Data.ZMod.QuotientGroup

/-! The abstract shape of an invariant map. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {A : Type*} [Group A]

/-- An invariant isomorphism onto the `n`-torsion. -/
structure IsInvariant (n : ℕ) (I : A →* Multiplicative QZ) : Prop where
  injective : Injective I
  mem_range (x : Multiplicative QZ) : x ∈ I.range ↔ x ^ n = 1

/-- Canonical generator attached to an invariant isomorphism. -/
def invGen (n : ℕ) (I : A →* Multiplicative QZ) : A :=
  Function.invFun I (Multiplicative.ofAdd (QZ.frac n))

namespace IsInvariant

variable {n : ℕ} {I : A →* Multiplicative QZ} (h : IsInvariant n I)
include h

theorem map_pow_eq_one (a : A) : I a ^ n = 1 :=
  (h.mem_range _).mp ⟨_, rfl⟩

theorem pow_eq_one (a : A) : a ^ n = 1 := by
  apply h.injective
  rw [map_pow, h.map_pow_eq_one, map_one]

theorem invGen_spec : I (invGen n I) = Multiplicative.ofAdd (QZ.frac n) :=
  Function.invFun_eq ((h.mem_range _).mpr (congrArg Multiplicative.ofAdd (QZ.nsmul_frac n)))

theorem mem_zpowers (hn : n ≠ 0) (a : A) : a ∈ Subgroup.zpowers (invGen n I) := by
  obtain ⟨k, hk⟩ := QZ.eq_zsmul_frac hn (x := (I a).toAdd)
    (congrArg Multiplicative.toAdd (h.map_pow_eq_one a))
  refine ⟨k, h.injective ?_⟩
  rw [map_zpow, h.invGen_spec]
  exact congrArg Multiplicative.ofAdd hk.symm

theorem order_invGen (hn : n ≠ 0) : orderOf (invGen n I) = n := by
  rw [← orderOf_injective I h.injective, h.invGen_spec]
  exact QZ.addOrderOf_frac n hn

theorem card (hn : n ≠ 0) : Nat.card A = n := by
  have ht : Subgroup.zpowers (invGen n I) = ⊤ := top_unique fun a _ => h.mem_zpowers hn a
  rw [← Subgroup.card_top, ← ht, Nat.card_zpowers, h.order_invGen hn]

end IsInvariant

theorem IsInvariant.of_injective [Finite A] {I : A →* Multiplicative QZ}
    (hi : Injective I) : IsInvariant (Nat.card A) I := by
  let n := Nat.card A
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let H := Subgroup.zpowers (Multiplicative.ofAdd (QZ.frac n))
  have hc : Nat.card H = n := (Nat.card_zpowers _).trans (QZ.addOrderOf_frac _ hn)
  have : Finite H := Nat.finite_of_card_ne_zero (by rwa [hc])
  have hmem (x : Multiplicative QZ) (hx : x ^ n = 1) : x ∈ H := by
    obtain ⟨k, hk⟩ := QZ.eq_zsmul_frac hn (x := x.toAdd) (congrArg Multiplicative.toAdd hx)
    exact ⟨k, congrArg Multiplicative.ofAdd hk.symm⟩
  have hp (a) : I a ^ n = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  let f (a) : H := ⟨I a, hmem _ (hp _)⟩
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b e => hi (congrArg Subtype.val e), hc.symm⟩
  refine ⟨hi, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨a, rfl⟩; exact hp a
  · obtain ⟨a, ha⟩ := hb.surjective ⟨x, hmem x hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩

end OAI.NumberTheory.Langlands.CFT
