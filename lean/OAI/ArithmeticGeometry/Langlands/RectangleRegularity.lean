module

public import OAI.ArithmeticGeometry.Langlands.QuotientLength
public import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

import OAI.Combinatorics.Langlands.CyclicWalkGap

/-!
# Regularity and length of rectangles
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

open Submodule
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p

theorem boxRect_one (r : ℚ) : boxRect p 1 r = boxPair (p : A) (boxBracket p r) := by
  rw [boxRect, pow_one]

theorem boxRect_pow (n : ℕ) (r : ℚ) : (p : A)^n ∈ boxRect p n r :=
  boxPair_left _ _

theorem boxRect_bracket (n : ℕ) (r : ℚ) : boxBracket p r ∈ boxRect p n r :=
  boxPair_right _ _

theorem boxRect_anti {n m : ℕ} {r s : ℚ} (h : n ≤ m) (h' : r ≤ s) :
    boxRect p m s ≤ boxRect p n r :=
  boxPair_mono (pow_dvd_pow _ h) (boxBracket_dvd p h')

theorem boxP_regular_mod (r : ℚ) : BoxRegularMod (p : A) (boxBracket p r) := by
  apply BoxRegularMod.swap _ (IsRegular.of_ne_zero (boxP_ne_zero p))
  intro a h
  exact ((boxP_prime p).dvd_or_dvd h).resolve_left (boxP_not_dvd_boxBracket p r)

theorem boxBracket_regular_mod (n : ℕ) (r : ℚ) :
    BoxRegularMod (boxBracket p r) ((p : A)^n) :=
  ((boxP_regular_mod p r).pow n).swap (IsRegular.of_ne_zero (boxBracket_ne_zero p r))

theorem boxRect_mul_pow_mem (n m : ℕ) (r : ℚ) (a : A) :
    (p : A)^n * a ∈ boxRect p (n+m) r ↔ a ∈ boxRect p m r := by
  rw [boxRect, pow_add]
  exact ((boxP_regular_mod p r).pow n).cancel _ _

theorem boxRect_mul_bracket_mem (n : ℕ) {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (a : A) :
    boxBracket p r * a ∈ boxRect p n (r+s) ↔ a ∈ boxRect p n s := by
  rw [boxRect, boxRect, boxBracket_add p hr hs, boxPair_comm,
    (boxBracket_regular_mod p n r).cancel, boxPair_comm]

theorem mem_boxPair_p (a b : A) :
    b ∈ boxPair (p : A) a ↔ boxVal p a ≤ boxVal p b := by
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := mem_boxPair.mp h
    rw [boxVal_congr p (b := y * a) (a := x * p + y * a) (by simp),
      boxVal_mul]
    exact le_add_self
  · intro h
    obtain ⟨y,x,hx⟩ := boxVal_div p h
    exact mem_boxPair.mpr ⟨x,y, by rw [mul_comm x, ← hx, sub_add_cancel]⟩

theorem mem_boxRect_one (r : ℚ) (x : A) :
    x ∈ boxRect p 1 r ↔ ENNReal.ofReal (r * Real.log p) ≤ boxVal p x := by
  rw [boxRect_one, mem_boxPair_p, boxVal_boxBracket]

/-- Explicit length above mod `p`, including non-finitely generated cases. -/
theorem boxOut_residue (I : Ideal A) (h : (p : A) ∈ I) :
    boxOut p ⊤ I = ⨅ x ∈ I, boxVal p x := by
  rw [boxOut_eq]
  apply valGap_residue (Ideal.span {(p : A)}) _ ((Submodule.span_singleton_le_iff_mem ..).mpr h)
    (boxVal_one p)
  intro x y h
  obtain ⟨a, ha⟩ := boxVal_div p h
  exact ⟨a, Ideal.mem_span_singleton.mpr ha,
    ((boxVal_mul p a x).symm.trans (boxVal_congr p ha).symm).le⟩

theorem boxOut_pair_p (a : A) :
    boxOut p ⊤ (boxPair (p : A) a) = boxVal p a := by
  rw [boxOut_residue _ _ (boxPair_left _ _)]
  exact le_antisymm (iInf₂_le a (boxPair_right _ _))
    (le_iInf₂ fun x hx ↦ (mem_boxPair_p p a x).mp hx)

/-- Length of a rectangle, including degenerate rectangles. -/
theorem boxLen_rect (n : ℕ) (r : ℚ) :
    boxLen p (A ⧸ boxRect p n r) = n * ENNReal.ofReal (r * Real.log p) := by
  induction n with
  | zero =>
    rw [boxLen_quotient, boxRect, pow_zero, boxPair_one_left, boxOut_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [boxRect, pow_succ', boxLen_exact _ _ ((boxP_regular_mod p r).inj _)
      (boxPair_exact _ _ _) (factor_surjective _)]
    rw [← boxRect, ih, boxLen_quotient, boxOut_pair_p,
      boxVal_boxBracket, Nat.cast_succ, add_mul, one_mul]

theorem boxReal_rect (n : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    boxReal p (A ⧸ boxRect p n r) = n * (r * Real.log p) := by
  rw [boxReal, boxLen_rect, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (Rat.cast_nonneg.mpr hr) (boxLog_pos p).le)]

theorem boxOut_rect (n : ℕ) (r : ℚ) :
    boxOut p ⊤ (boxRect p n r) = n * ENNReal.ofReal (r * Real.log p) := by
  rw [← boxLen_quotient, boxLen_rect]

theorem boxBound_rect (n : ℕ) (r : ℚ) : BoxBound p (A ⧸ boxRect p n r) n r := by
  constructor
  · intro x
    rw [Algebra.smul_def, show algebraMap A (A ⧸ boxRect p n r) _ = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (boxRect_pow p n r), zero_mul]
  · intro x
    rw [Algebra.smul_def, show algebraMap A (A ⧸ boxRect p n r) _ = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (boxRect_bracket p n r), zero_mul]

theorem boxSmall_rect (n : ℕ) (r : ℚ) : BoxSmall p (A ⧸ boxRect p n r) :=
  ⟨boxPair_fp _ _, n, r, boxBound_rect p n r⟩

end OAI.ArithmeticGeometry.Langlands
