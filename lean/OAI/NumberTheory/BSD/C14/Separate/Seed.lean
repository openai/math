module

public import OAI.NumberTheory.BSD.C14.Separate.Sizes

/-!
# Internal sizes for separation

`C` dominates peak constants, depending only on the curve.
`m` starts the doubling argument. `H` is a coarser dyadic bin count
used at all scales (we allow losing a very small fixed fraction of entropy).
We use a single starting parameter inside `Seed`, held fixed
as `u : OAI.NumberTheory.ShaFiniteness.Param` gets large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Separate
open Filter

/-- Internal fixed constants for a separator. -/
structure Seed where
  C : ℝ
  t : ℕ
  big_t : Real.exp 1e100 ≤ t
  cost : 1 ≤ C ∧ C ≤ t

attribute [money_add Seed.C] Seed.cost
attribute [money_add Seed.t] Seed.big_t

/-- A dyadic level, keeping large naturals opaque. -/
def dy (k : ℕ) : ℕ := (ShaFiniteness.Param.pow2Aux k).1

@[money_add dy] lemma dy_eq (k : ℕ) : dy k = 2 ^ k := (ShaFiniteness.Param.pow2Aux k).2

instance (k) : NeZero (dy k) := ⟨by rw [dy_eq]; positivity⟩

lemma dy_dvd {k j} (h : k ≤ j) : dy k ∣ dy j := by
  rw [dy_eq, dy_eq]
  exact pow_dvd_pow _ h

namespace Seed
variable (s : Seed)

lemma exists_C (C : ℝ) (h : 1 ≤ C) : ∃ s : Seed, s.C = C := by
  let t : Seed := {
    C := C
    t := ⌈max (Real.exp 1e100) C⌉₊
    big_t := le_trans (le_max_left ..) (Nat.le_ceil _)
    cost := ⟨h, le_trans (le_max_right ..) (Nat.le_ceil _)⟩ }
  exact ⟨t, rfl⟩

@[money_unfold] def start : ℕ := 100000000000000 * s.t
@[money_unfold] def m : ℕ := dy s.start
@[money_unfold] def H : ℕ := dy (99999999999999 * s.t)

/-- Divisor of the centered Gaussian reading (making rms at `m` equal to 1/4). -/
@[money_unfold] def β : ℝ := 4 * Real.sqrt (2 * Real.log s.m)

lemma H_dvd_m : s.H ∣ s.m := dy_dvd (by money)

lemma β_pos : 0 < s.β := by money

instance : NeZero s.H := inferInstanceAs (NeZero (dy _))
instance : NeZero s.m := inferInstanceAs (NeZero (dy _))

def f : ℚ := (s.m : ℚ)^20
def h : ℚ := 1 / s.f

lemma f_cast : (s.f : ℝ) = (s.m : ℝ)^20 := by unfold f; push_cast; rfl

lemma h_cast : (s.h : ℝ) = 1 / (s.f : ℝ) := by unfold h; push_cast; rfl

/-- Small width and depth. -/
def sizes : Sizes where
  m := s.m
  pow_two := ⟨_, dy_eq _⟩
  eight_le_m := by money
  f := s.f
  h := s.h
  h_pos := Rat.cast_pos (K := ℝ) |>.mp (by rw [h_cast, f_cast]; money)
  two_h_lt := Rat.cast_lt (K := ℝ) |>.mp (by
    rw [Rat.cast_mul, Rat.cast_ofNat, h_cast, f_cast]; money)

/-- Return parameter large compared with `s`. -/
@[money_unfold] def Active (u : ShaFiniteness.Param) : Prop := s.m ≤ u.t

lemma eventually_active : ∀ᶠ u in ShaFiniteness.large, s.Active u :=
  ShaFiniteness.Param.tendsto_t.eventually (eventually_ge_atTop _)

end Seed

/-- Final depth of doubling. -/
@[money_unfold] def last (u : ShaFiniteness.Param) : ℕ := (100 * ShaFiniteness.Param.B) * u.t

lemma dy_last (u : ShaFiniteness.Param) : dy (last u) = u.D :=
  (dy_eq _).trans u.D_dyadic.symm

lemma dy_dvd_D {u : ShaFiniteness.Param} {k} (h : k ≤ last u) : dy k ∣ u.D := by
  rw [← dy_last]; exact dy_dvd h

variable {s : Seed} {u : ShaFiniteness.Param}

lemma Seed.Active.start_le (h : s.Active u) : s.start ≤ last u := by money

lemma Seed.Active.m_dvd (h : s.Active u) : s.m ∣ u.D := dy_dvd_D h.start_le

lemma Seed.Active.H_dvd (h : s.Active u) : s.H ∣ u.D := s.H_dvd_m.trans h.m_dvd

/-- Error allowed for rounding and stabilization. -/
@[money_unfold] def τ (u : ShaFiniteness.Param) : ℝ := 1 / (u.D : ℝ)^10

lemma τ_pos (u : ShaFiniteness.Param) : 0 < τ u := by money

end OAI.NumberTheory.BSD.C14.Separate
