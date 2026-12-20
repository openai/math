module
public import OAI.NumberTheory.BSD.C04.Box
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Sufficient digit precision
-/

public section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.BSD.C02

@[expose] def Enough (p : Nat.Primes) (k : ℕ) (B : Box) (D : ℝ) : Prop :=
  B.h + D / B.band.lower / Real.log p.val < k

variable {p : Nat.Primes} {k k' : ℕ} {B B' : Box} {D D' : ℝ}

lemma Enough.precision (e : Enough p k B D) (hk : k ≤ k') :
    Enough p k' B D :=
  lt_of_lt_of_le e (by exact_mod_cast hk)

lemma Enough.duration (e : Enough p k B D) (h : D' ≤ D) :
    Enough p k B D' := by
  have hp := (Real.log_pos (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt)).le
  refine lt_of_le_of_lt ?_ e
  gcongr
  exact B.band.lower_pos.le

lemma Enough.mono (e : Enough p k B D) (hB : B' ≤ B) (hD : D' ≤ D) (hD0 : 0 ≤ D) :
    Enough p k B' D' := by
  have hp := (Real.log_pos (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt)).le
  exact lt_of_le_of_lt (add_le_add hB.2
    (div_le_div_of_nonneg_right
      (div_le_div₀ hD0 hD B.band.lower_pos (Band.lower_anti hB.1)) hp)) e

lemma eventually_enough (p : Nat.Primes) (B : Box) (D : ℝ) :
    ∀ᶠ k in atTop, Enough p k B D :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

end OAI.NumberTheory.BSD.C02
