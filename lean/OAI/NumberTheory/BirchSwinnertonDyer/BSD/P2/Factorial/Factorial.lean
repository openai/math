module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountDefs

/-!
# Normalizations for the factorial ultrafilter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter Topology Count

namespace Factorial

instance : Inhabited Factorial := ⟨⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩⟩

abbrev f (u : Factorial) : Filter ℕ := u.u.toFilter

theorem tendsto_factorial (u : Factorial) : Tendsto Nat.factorial u.f atTop :=
  (tendsto_atTop_mono Nat.self_le_factorial tendsto_id).mono_left u.toFilter_le

theorem tendsto_factorial_real (u : Factorial) :
    Tendsto (fun n => (n.factorial : ℝ)) u.f atTop :=
  tendsto_natCast_atTop_atTop.comp u.tendsto_factorial

def normalizer (c : ℝ) : ℝ := if 0 < c then c else 1

theorem normalizer_pos (c : ℝ) : 0 < normalizer c := by
  unfold normalizer
  split <;> positivity


/-- Normalization factor c should be positive. Degree r counts the growing coordinates. -/
def scale (u : Factorial) (r : ℕ) (c : ℝ) : Scale where
  u := u.u
  k := Nat.factorial
  s n := (n.factorial : ℝ) ^ (r + 1) * normalizer c
  k_pos := Nat.factorial_pos
  k_top := tendsto_factorial _
  s_pos n := mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos n) _) (normalizer_pos _)
  s_top := ((tendsto_pow_atTop (by omega : r+1 ≠ 0)).comp
    u.tendsto_factorial_real).atTop_mul_const' (normalizer_pos _)
  slow := by
    have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      u.tendsto_factorial_real).const_mul ((r+1 : ℕ) : ℝ)).add
      ((tendsto_const_nhds (x := Real.log (normalizer c))).div_atTop u.tendsto_factorial_real)
    rw [mul_zero, add_zero] at h
    apply h.congr
    intro n
    rw [Real.log_mul _ (normalizer_pos _).ne', Real.log_pow, add_div, mul_div_assoc]
    · rfl
    · exact pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos n).ne')

theorem scale_s (u : Factorial) (r : ℕ) {c : ℝ} (h : 0 < c) (n : ℕ) :
    (u.scale r c).s n = (n.factorial : ℝ) ^ (r + 1) * c := by
  simp [scale, normalizer, h]

theorem eventually_nat {q : ℚ} (h : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℚ) = q * n.factorial := by
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial q.den_pos hn
  refine ⟨q.num.toNat * m, ?_⟩
  rw [hm, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)

theorem eventually_floor {q : ℚ} (h : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, (⌊q * n.factorial⌋₊ : ℚ) = q * n.factorial := by
  filter_upwards [eventually_nat h] with n hn
  obtain ⟨m,hm⟩ := hn
  rw [← hm, Nat.floor_natCast]

theorem eventually_floor_real {q : ℚ} (h : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, (⌊(q:ℝ) * n.factorial⌋₊ : ℝ) = q * n.factorial := by
  filter_upwards [eventually_nat h] with n hn
  obtain ⟨m,hm⟩ := hn
  have : (m : ℝ) = (q:ℝ) * n.factorial := by exact_mod_cast hm
  rw [← this, Nat.floor_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial
