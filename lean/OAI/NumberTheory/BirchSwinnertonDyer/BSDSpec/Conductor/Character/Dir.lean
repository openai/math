module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core

/-!
# Relations of cyclic conductor twists
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open Abelian Multiplicative

variable {q : Nat.Primes} {n : ℕ} {z : ℂ} (χ : Character q n)

theorem phase_apply (hn : n ≠ 0) (hz : z^n = 1) (x) :
    phase n z x = z ^ x.toAdd.val := by
  rw [phase, _root_.dite_eq_left ⟨hn,hz⟩]
  rfl

theorem dir_of_nat (hz : z^n = 1) {u} {k : ℕ} (hu : χ u = k) :
    χ.dir z u = z ^ k := by
  rw [χ.dir_pow χ.pos.ne' hz, hu, ZMod.val_natCast, ← pow_eq_pow_mod _ hz]

theorem dir_ne (hz : z^n = 1) (hz' : z ≠ 1) : χ.dir z ≠ 1 := by
  intro e
  obtain ⟨u, hu⟩ := χ.surjective (1 : ℕ)
  apply hz'
  rw [← pow_one z, ← χ.dir_of_nat hz hu, e, MulChar.one_apply u.isUnit]

theorem dir_even (z : ℂ) : (χ.dir z).Even := by
  change χ.dir z (-1 : (ZMod q.val)ˣ) = _
  rw [dir, MulChar.ofUnitHom_coe]
  change phase n z (χ.hom _) = _
  rw [χ.even, map_one]

theorem dir_one : χ.dir 1 = 1 := by
  ext u
  rw [χ.dir_pow χ.pos.ne' (one_pow _), one_pow, MulChar.one_apply u.isUnit]

theorem dir_inv (hz : z^n = 1) : χ.dir z⁻¹ = (χ.dir z)⁻¹ := by
  ext u
  rw [MulChar.inv_apply_eq_inv, χ.dir_pow χ.pos.ne' hz,
    χ.dir_pow χ.pos.ne' (by simp [inv_pow, hz]), inv_pow, Ring.inverse_eq_inv]

variable {m : ℕ}

theorem pow_one_of_lower (h : m ∣ n) (hz : z^m = 1) : z^n = 1 := by
  obtain ⟨_,rfl⟩ := h
  rw [pow_mul, hz, one_pow]

theorem dir_lower (h : m ∣ n) (hz : z^m = 1) :
    (χ.lower h).dir z = χ.dir z := by
  have := χ.neZero
  ext u
  rw [χ.dir_pow χ.pos.ne' (pow_one_of_lower h hz)]
  apply dir_of_nat _ hz
  rw [lower_apply, ZMod.cast_eq_val]

theorem geo_one : χ.geo 1 = 1 := by
  ext g
  rw [geo_apply, dir_one, MulChar.one_apply (Units.isUnit _), inv_one]
  rfl

theorem geo_lower (h : m ∣ n) (hz : z^m = 1) :
    (χ.lower h).geo z = χ.geo z := by
  ext g
  rw [geo_apply, geo_apply, dir_lower _ _ hz]

theorem twistLine_geo_open (z : ℂ) : IsOpen (SetLike.coe (twistLine (χ.geo z)).ker) :=
  χ.abs_lc {x | algebraMap ℂ (Module.End ℂ ℂ) ((phase n z x)⁻¹) = 1}

theorem gauss_mul (hz : z^n = 1) (hz' : z ≠ 1) :
    gaussSum (χ.dir z)⁻¹ ZMod.stdAddChar * gaussSum (χ.dir z) ZMod.stdAddChar =
      (q.val : ℂ) := by
  rw [← mul_gaussSum_inv_eq_gaussSum (χ.dir z), χ.dir_even, one_mul]
  simpa only [inv_inv, ZMod.card] using
    gaussSum_mul_gaussSum_eq_card (inv_ne_one.mpr (χ.dir_ne hz hz'))
      (ZMod.isPrimitive_stdAddChar q.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
