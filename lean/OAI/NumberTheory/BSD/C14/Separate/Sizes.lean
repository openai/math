module

public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Constants from the separator for use in detection

Independent of return parameter. `m = 2^s`.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C14

structure Sizes where
  m : ℕ
  pow_two : ∃ s : ℕ, m = 2 ^ s
  eight_le_m : 8 ≤ m
  f : ℚ
  h : ℚ
  h_pos : 0 < h
  two_h_lt : 2 * h < f

namespace Sizes
variable (s : Sizes)

lemma m_pos : 0 < s.m := lt_of_lt_of_le (by decide) s.eight_le_m

instance : NeZero s.m := ⟨s.m_pos.ne'⟩

lemma f_pos : 0 < s.f := lt_trans (mul_pos (by norm_num) s.h_pos) s.two_h_lt

end Sizes
end OAI.NumberTheory.BSD.C14
