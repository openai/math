module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Inverting nilpotent plus expensive
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Preadditive
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [FDel C]
variable {D : Type*} [Category* D]
variable {X : C} (F : C ⥤ D)

@[expose]
def Inverting : Prop :=
  ∀ X, ∃ r, ∀ g : X ⟶ X, Del r g → IsIso (F.map (𝟙 _ - g))

private lemma iso_middle {Y : D} {f g h : Y ⟶ Y} (l : f ≫ g = h) (r : g ≫ f = h)
    [IsIso h] : IsIso f := by
  have : Epi f := epi_of_epi_fac r
  have e : f ≫ g ≫ inv h = 𝟙 _ := by rw [← assoc, l, IsIso.hom_inv_id]
  exact ⟨_,e,(cancel_epi f).mp (by rw [← assoc, e, id_comp, comp_id])⟩

private lemma pow_del {a : End X} {r : ℝ} (h : Del r a) (n : ℕ) :
    Del (↑n * r) (a ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Del.id _
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    exact ih.comp h

variable (hf : Inverting F)
include hf

/-- Object-dependent test for large delays suffices for every positive delay. -/
lemma positive {a : X ⟶ X} {r : ℝ} (hr : 0 < r) (ha : Del r a) :
    IsIso (F.map (𝟙 _ - a)) := by
  obtain ⟨t,h⟩ := hf X
  obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
  let b : End X := a
  have := h (b ^ n) ((pow_del ha n).mono ((div_lt_iff₀ hr).mp hn).le)
  refine iso_middle (g := F.map (∑ i ∈ Finset.range n, b ^ i))
    (h := F.map (𝟙 _ - b ^ n)) ?_ ?_
  · rw [← F.map_comp]
    exact congrArg F.map (geom_sum_mul_neg b n)
  · rw [← F.map_comp]
    exact congrArg F.map (mul_neg_geom_sum b n)

/-- Invert in two stages: nilpotent, then positive delay. -/
lemma perturb (a b : X ⟶ X) (m : ℕ) {r R : ℝ} (hr : 0 ≤ r)
    (ha : Del (-r) a) (nil : End.of a ^ m = 0)
    (hb : Del R b) (pos : m * r < R) :
    IsIso (F.map (𝟙 X + a + b)) := by
  let S := ∑ i ∈ Finset.range m, (-End.of a)^i
  have l : S ≫ (𝟙 _ + a) = 𝟙 _ := by
    have := mul_neg_geom_sum (-End.of a) m
    rw [sub_neg_eq_add, neg_pow (End.of a) m, nil, mul_zero, sub_zero] at this
    exact this
  have k : (𝟙 _ + a) ≫ S = 𝟙 _ := by
    have := geom_sum_mul_neg (-End.of a) m
    rw [sub_neg_eq_add, neg_pow (End.of a) m, nil, mul_zero, sub_zero] at this
    exact this
  have d : Del (-(m * r)) S := by
    refine Del.sum fun i hi => (pow_del ha.neg i).mono ?_
    rw [mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) hr
  have : IsIso (𝟙 X + a : X ⟶ X) := ⟨_,k,l⟩
  have z := positive F hf (by rw [← sub_eq_add_neg]; exact sub_pos.mpr pos) (hb.comp d).neg
  rw [sub_neg_eq_add] at z
  have e : (𝟙 _ + b ≫ S) ≫ (𝟙 _ + a) = 𝟙 _ + a + b := by
    rw [add_comp, id_comp, assoc, l, comp_id]
  rw [← e, F.map_comp]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
