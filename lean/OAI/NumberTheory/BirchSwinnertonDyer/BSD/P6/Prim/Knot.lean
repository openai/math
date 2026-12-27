module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Character

/-!
# Quarter-turn smoothing polynomial
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open scoped West

variable {p : Nat.Primes} {u : Gauss ℤ}

@[expose] def knot (u : Gauss ℤ) : ℕ := (2*gNorm u)*(2*gNorm u+2)

lemma Quarter.norm (hu : Quarter p u) : (gNorm u : ZMod p) = 1 := by
  rw [← norm_gCast_eq, hu.rot, norm_gI]

private lemma two (hp : p.val ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply hp
  rw [← Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two, ← ZMod.natCast_eq_zero_iff]
  exact_mod_cast h

lemma knot_coprime (hu : Quarter p u) (hp : p.val ≠ 2) : p.val.Coprime (knot u) := by
  rw [p.property.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, knot]
  push_cast
  rw [hu.norm, show (2:ZMod p)*1*(2*1+2) = 2^3 by ring]
  exact pow_ne_zero 3 (two hp)

lemma gIU_fourth : (gIU : GLabel p) ^ 4 = 1 := by
  rw [show 4 = 2*2 from rfl, pow_mul, gIU_sq]
  simp

lemma knot_mul (u : Gauss ℤ) {R : Type*} [CommRing R] (t : Rˣ)
    (ht : t ^ 4 = 1) (hm : IsUnit (t.val - 1)) :
    (2*gNorm u + 2 + t.val + (t⁻¹).val) *
      (2*gNorm u - t.val - (t⁻¹).val) = (knot u : R) := by
  let s := t.val + (t⁻¹).val
  have e : s * t.val = t.val^2 + 1 := by rw [add_mul, Units.inv_mul, sq]
  have h : s * (s + 2) = 0 := by
    apply (t.isUnit.pow 2).mul_left_cancel
    rw [show t.val^2 * (s * (s + 2)) =
      (s*t.val)*(s*t.val+2*t.val) by ring, e, mul_zero]
    apply hm.mul_left_cancel
    have h : t.val ^ 4 = 1 := congrArg Units.val ht
    linear_combination (t.val+1)*h
  rw [knot]
  push_cast
  unfold s at h
  linear_combination -h

lemma card_gLabel_tame (hp : p.val ≠ 2) :
    p.val.Coprime (Nat.card (GLabel p)) :=
  p.property.coprime_iff_not_dvd.mpr (not_dvd_card_label p hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
