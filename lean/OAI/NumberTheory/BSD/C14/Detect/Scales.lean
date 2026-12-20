module
public import OAI.NumberTheory.BSD.C14.Separate.Sizes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Sizes

variable (s : Sizes)

/-- Largest test slope. -/
def l : ℕ := ⌈s.f / s.h⌉₊ + 2

/-- Test slopes. -/
def tests : Finset ℤ := (Finset.Icc (-(s.l : ℤ)) s.l).erase 0

/-- Clearing integer and multiplier on output center. -/
def M : ℕ := (2 * s.l).factorial

/-- Depth per slope. -/
def a : ℚ := s.f / s.tests.card

/-- Total cost along y from graph shortenings. -/
def spread : ℚ := ∑ k ∈ s.tests, s.a * (k:ℚ)^2

/-- Depth of torsion shortening. Use one extra term. -/
def r : ℚ := s.tests.card * (2*s.a)

/-- Width for second coordinate and extra coordinate. Allows for
transfer cost, all graphs, full shortening at torsion and one more site. -/
def wide (w : ℚ) : ℚ := 8*w*s.M^2 + s.spread + s.r*s.M^2 + 2*s.h

theorem two_le_l : 2 ≤ s.l := Nat.le_add_left ..

theorem M_pos : 0 < s.M := Nat.factorial_pos _

theorem mem_tests {k : ℤ} : k ∈ s.tests ↔ k ≠ 0 ∧ |k| ≤ s.l := by
  rw [tests, Finset.mem_erase, Finset.mem_Icc, abs_le]

theorem neg_mem_tests {k : ℤ} : -k ∈ s.tests ↔ k ∈ s.tests := by
  rw [mem_tests, mem_tests, neg_ne_zero, abs_neg]

theorem card_tests : s.tests.card = 2*s.l := by
  rw [tests, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  omega

theorem four_le_card : 4 ≤ s.tests.card := by rw [card_tests]; have := s.two_le_l; omega
theorem card_pos : 0 < s.tests.card := lt_of_lt_of_le (by decide) s.four_le_card
theorem a_pos : 0 < s.a := div_pos s.f_pos (by exact_mod_cast s.card_pos)
theorem card_mul_a : s.tests.card * s.a = s.f :=
  mul_div_cancel₀ _ (by exact_mod_cast s.card_pos.ne')

theorem a_lt_h : s.a < s.h := by
  apply (div_lt_iff₀ (by exact_mod_cast s.card_pos)).mpr
  rw [mul_comm]
  apply (div_lt_iff₀ s.h_pos).mp
  refine lt_of_le_of_lt (Nat.le_ceil _) ?_
  rw [card_tests]
  exact_mod_cast (show ⌈s.f / s.h⌉₊ < 2*s.l by unfold l; omega)

theorem spread_nonneg : 0 ≤ s.spread :=
  Finset.sum_nonneg fun _ _ => mul_nonneg s.a_pos.le (sq_nonneg _)
theorem r_pos : 0 < s.r :=
  mul_pos (by exact_mod_cast s.card_pos) (mul_pos (by decide) s.a_pos)

theorem sum_tests : ∑ k ∈ s.tests, k = 0 := by
  have h (k : ℤ) : k ∈ s.tests → -k ∈ s.tests := s.neg_mem_tests.mpr
  have hsum : ∑ k ∈ s.tests, k = ∑ k ∈ s.tests, -k :=
    Finset.sum_nbij' (fun k => -k) (fun k => -k) h h
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => (neg_neg _).symm)
  rw [Finset.sum_neg_distrib] at hsum
  omega

theorem sub_dvd_M {i j : ℤ} (hi : i ∈ s.tests) (hj : j ∈ s.tests) (hne : i ≠ j) :
    i - j ∣ (s.M : ℤ) := by
  have hi' := abs_le.mp (s.mem_tests.mp hi).2
  have hj' := abs_le.mp (s.mem_tests.mp hj).2
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_factorial (by omega) (by omega)

theorem le_wide (w : ℚ) : 8*w*s.M^2 ≤ s.wide w := by
  unfold wide
  exact (((le_add_of_nonneg_right s.spread_nonneg).trans
    (le_add_of_nonneg_right (mul_nonneg s.r_pos.le (sq_nonneg _)))).trans
    (le_add_of_nonneg_right (mul_nonneg (by decide) s.h_pos.le)))

theorem wide_gt {w : ℚ} (hw : 0 ≤ w) :
    s.spread + s.r*s.M^2 + s.h < s.wide w := by
  unfold wide
  have : 0 ≤ 8*w*(s.M:ℚ)^2 := mul_nonneg (mul_nonneg (by decide) hw) (sq_nonneg _)
  linarith only [this, s.h_pos]

end OAI.NumberTheory.BSD.C14.Sizes
