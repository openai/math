module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Skew

/-!
# Pure vectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate] {R S : Type*} [CommRing R] [CommRing S]

def gDelta : Gauss R := gI - star gI

def gJ : Gauss R := if gB = 0 then gI else gDelta

def gUnit (s : ℤ) : Gauss R := if s = 1 then 1 else gJ

@[simp] theorem gUnit_one : (gUnit 1 : Gauss R) = 1 := _root_.ite_eq_left rfl

@[simp] theorem gUnit_neg : (gUnit (-1) : Gauss R) = gJ := _root_.ite_eq_right (by decide)

@[simp] theorem re_gDelta : (gDelta : Gauss R).re = -(gB : R) := by simp [gDelta]

@[simp] theorem im_gDelta : (gDelta : Gauss R).im = 2 := by simp [gDelta, one_add_one_eq_two]

@[simp] theorem star_gDelta : star (gDelta : Gauss R) = -gDelta := by simp [gDelta]

@[simp] theorem star_gJ : star (gJ : Gauss R) = -gJ := by
  by_cases h : gB = 0 <;> simp [gJ, h, star_gI]

theorem star_gUnit {s : ℤ} (h : s = 1 ∨ s = -1) :
    star (gUnit s : Gauss R) = s • gUnit s := by
  rcases h with rfl|rfl <;> simp

theorem skew_pure (g : GalAbs ℚ) (z : Gauss R) (hz : star z = -z) :
    skew g z = (gChar g).val • z := by
  by_cases h : g ∈ gSub
  · simp [skew_pos h, (gChar_eq_one g).mpr h]
  simp [skew_neg h, (gChar_eq_neg g).mpr h, hz]

theorem skew_gDelta (g : GalAbs ℚ) :
    skew g (gDelta : Gauss R) = (gChar g).val • gDelta :=
  skew_pure g _ star_gDelta

theorem skew_gJ (g : GalAbs ℚ) : skew g (gJ : Gauss R) = (gChar g).val • gJ :=
  skew_pure g _ star_gJ

theorem im_gDelta_mul (z : Gauss R) : (gDelta * z).im = gTrace z := by
  simp [gTrace_apply]; ring

theorem smul_gDelta (z : Gauss R) : z.im • gDelta = z - star z := by
  ext <;> simp <;> ring

theorem gUnit_primitive (s : ℤ) :
    ∃ z : Gauss R, (z * gUnit s).im = 1 := by
  unfold gUnit
  split
  · exact ⟨gI, by simp⟩
  · rcases gB_cases with h|h
    · exact ⟨1, by simp [gJ, h]⟩
    · exact ⟨gI, by norm_num [gJ, h]⟩

@[simp] theorem gUnit_ne_zero [Nontrivial R] (s : ℤ) : (gUnit s : Gauss R) ≠ 0 := by
  obtain ⟨z,hz⟩ := gUnit_primitive (R := R) s
  intro h; simp [h] at hz

@[simp] theorem gDelta_ne_zero [CharZero R] : (gDelta : Gauss R) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp at this

variable (f : R →+* S)

@[simp] theorem gMap_gDelta : gMap f gDelta = gDelta := by simp [gDelta]

@[simp] theorem gMap_gJ : gMap f gJ = gJ := by unfold gJ; split <;> simp

@[simp] theorem gMap_gUnit (s : ℤ) : gMap f (gUnit s) = gUnit s := by unfold gUnit; split <;> simp

@[simp] theorem gCast_gDelta : gCast R gDelta = gDelta := gMap_gDelta _

@[simp] theorem gCast_gJ : gCast R gJ = gJ := gMap_gJ _

@[simp] theorem gCast_gUnit (s : ℤ) : gCast R (gUnit s) = gUnit s := gMap_gUnit _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
