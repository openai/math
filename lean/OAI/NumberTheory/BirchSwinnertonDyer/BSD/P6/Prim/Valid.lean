module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.FrobAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Bound

/-!
# Ray condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {d D : ℕ}

theorem exists_unsound : ∃ q, ¬ Sound q := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd gNorm_gDelta_gt_one.ne'
  refine ⟨⟨q,hq⟩, fun h => ?_⟩
  have : (gNorm gDelta).Coprime q := (isUnit_gCast_mod_norm _).mp
    (by rw [gCast_gDelta]; exact delta_unit h)
  exact (hq.coprime_iff_not_dvd.mp this.symm) hd

def MainAt (d : ℕ) (a : Gauss ℤ) : Prop := ∃ b : Paint d, gCast _ a = b.val.val

structure Valid (d : ℕ) : Prop where
  ne : d ≠ 0
  support (q : Primes) : q.val ∣ d ↔ ¬ Sound q
  units (a : Gauss ℤ) : MainAt d a → gNorm a = 1 → a = 1

variable {a b : Gauss ℤ}

@[simp] theorem mainAt_one : MainAt d 1 := ⟨1,map_one _⟩

theorem MainAt.mul (ha : MainAt d a) (hb : MainAt d b) : MainAt d (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨x*y, by rw [map_mul,hx,hy]; rfl⟩

theorem MainAt.mul_iff (ha : MainAt d a) : MainAt d (a*b) ↔ MainAt d b := by
  refine ⟨?_, ha.mul⟩
  obtain ⟨x,hx⟩ := ha
  rintro ⟨y,hy⟩
  refine ⟨x⁻¹*y,x.val.isUnit.mul_right_inj.mp ?_⟩
  rw [← hx, ← map_mul,hy,hx]
  exact congrArg Units.val (mul_inv_cancel_left ..).symm

theorem MainAt.star (ha : MainAt d a) : MainAt d (star a) := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨Star.star x, by rw [gCast_star,hx]; rfl⟩

theorem MainAt.coprime (ha : MainAt d a) : (gNorm a).Coprime d := by
  obtain ⟨x,hx⟩ := ha
  rw [← isUnit_gCast_mod_norm,hx]; exact x.val.isUnit

theorem MainAt.of_dvd (ha : MainAt D a) [NeZero D] (hd : d ∣ D) : MainAt d a := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨dropPaint hd x, by rw [← gMod_cast hd,hx]; rfl⟩

theorem exists_mainAt {d D : ℕ} (hd : d.Coprime D) (z : Gd D) :
    ∃ a, MainAt d a ∧ gCast _ a = z := by
  have hu : IsUnit (d : Gd D) := by
    rw [← map_natCast (gCast (ZMod D)), isUnit_gCast_mod_norm, gNorm_natCast]
    exact hd.pow_left _
  obtain ⟨x,hx⟩ : (d : Gd D) ∣ z - 1 := hu.dvd
  obtain ⟨y,rfl⟩ := gCast_mod_surjective _ x
  refine ⟨d * y + 1, ⟨1, ?_⟩, ?_⟩
  · change _ = 1; simp
  · rw [map_add, map_mul, map_natCast, map_one, ← hx, sub_add_cancel]

theorem Valid.gt_one (h : Valid d) : 1 < d := by
  obtain ⟨q,hq⟩ := exists_unsound
  exact q.prop.one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h.ne) ((h.support _).mpr hq))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
