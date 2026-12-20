module
public import OAI.NumberTheory.HeckeWeil.Money.Arena

public section
namespace OAI.NumberTheory.HeckeWeil.Money.Translate

theorem rsub (a b : ℝ) : a - b = a + -b := sub_eq_add_neg _ _
theorem rdiv (a b : ℝ) : a / b = a * b⁻¹ := div_eq_mul_inv _ _
theorem rpowN (a : ℝ) (b : ℕ) : a ^ b = a ^ (b : ℝ) := (Real.rpow_natCast _ _).symm
theorem rpowZ (a : ℝ) (b : ℤ) : a ^ b = a ^ (b : ℝ) := (Real.rpow_intCast _ _).symm

theorem rmin (a b : ℝ) : min a b = -max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

theorem rnorm (a : ℝ) : ‖a‖ = |a| := Real.norm_eq_abs _
theorem rdist (a b : ℝ) : dist a b = |a - b| := Real.dist_eq _ _
theorem rsmul (a b : ℝ) : a • b = a * b := rfl
theorem nsmul (a : ℕ) (b : ℝ) : a • b = a * b := nsmul_eq_mul _ _
theorem zsmul (a : ℤ) (b : ℝ) : a • b = a * b := zsmul_eq_mul _ _

theorem nsucc (a : ℕ) : (a.succ : ℝ) = a + 1 := Nat.cast_succ _
theorem nadd (a b : ℕ) : ((a + b : ℕ) : ℝ) = a + (b : ℝ) := Nat.cast_add _ _

theorem nsub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem nmul (a b : ℕ) : ((a * b : ℕ) : ℝ) = a * (b : ℝ) := Nat.cast_mul _ _
theorem npow (a b : ℕ) : ((a ^ b : ℕ) : ℝ) = (a : ℝ) ^ b := Nat.cast_pow _ _

theorem ndiv (a b : ℕ) : ((a / b : ℕ) : ℝ) = (⌊(a : ℝ) / b⌋ : ℝ) := by
  rw [Int.floor_div_natCast]
  rw [Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]

theorem nmod (a b : ℕ) :
    ((a % b : ℕ) : ℝ) = (a : ℝ) - b * ((a / b : ℕ) : ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div a b

theorem nmin (a b : ℕ) : ((min a b : ℕ) : ℝ) = min (a : ℝ) b := by simp
theorem nmax (a b : ℕ) : ((max a b : ℕ) : ℝ) = max (a : ℝ) b := by simp
theorem toN (a : ℤ) : (a.toNat : ℝ) = max (a : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max a
theorem nabs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by simp

theorem zadd (a b : ℤ) : ((a + b : ℤ) : ℝ) = a + (b : ℝ) := Int.cast_add _ _
theorem zsub (a b : ℤ) : ((a - b : ℤ) : ℝ) = a - (b : ℝ) := Int.cast_sub _ _
theorem zneg (a : ℤ) : ((-a : ℤ) : ℝ) = -(a : ℝ) := Int.cast_neg _

theorem zmul (a b : ℤ) : ((a * b : ℤ) : ℝ) = a * (b : ℝ) := Int.cast_mul _ _
theorem zpow (a : ℤ) (b : ℕ) : ((a ^ b : ℤ) : ℝ) = (a : ℝ) ^ b := Int.cast_pow _ _
theorem zmin (a b : ℤ) : ((min a b : ℤ) : ℝ) = min (a : ℝ) b := by simp
theorem zmax (a b : ℤ) : ((max a b : ℤ) : ℝ) = max (a : ℝ) b := by simp
theorem zabs (a : ℤ) : ((|a| : ℤ) : ℝ) = |(a : ℝ)| := by simp
theorem znat (a : ℕ) : ((a : ℤ) : ℝ) = (a : ℝ) := by simp

theorem zceil (a : ℝ) : (⌈a⌉ : ℝ) = -(⌊-a⌋ : ℝ) := by rw [Int.floor_neg, Int.cast_neg, neg_neg]

theorem nfloor (a : ℝ) : (⌊a⌋₊ : ℝ) = max (⌊a⌋ : ℝ) 0 := by
  rw [← toN, Int.floor_toNat]

theorem nceil (a : ℝ) : (⌈a⌉₊ : ℝ) = max (⌈a⌉ : ℝ) 0 := by
  rw [← toN, Int.ceil_toNat]

theorem sciT (a b : ℕ) : (OfScientific.ofScientific a true b : ℝ) = (a : ℝ) / 10 ^ b := by
  simp [NNRatCast.ofScientific_eq_ite]

theorem sciF (a b : ℕ) : (OfScientific.ofScientific a false b : ℝ) = (a : ℝ) * 10 ^ b := by
  simp [NNRatCast.ofScientific_eq_ite]

theorem nzero : ((0 : ℕ) : ℝ) = 0 := by simp

theorem nn (a : ℕ) (x : ℝ) (hx : (a : ℝ) = x) : 0 ≤ x := hx ▸ Nat.cast_nonneg _

/-! Comparison equivalences. -/

theorem r_le (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  rfl

theorem r_lt (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  rfl

theorem r_eq (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  rfl

theorem n_le (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  simp

theorem n_lt (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  simp

theorem n_eq (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  simp

theorem n_gap (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : x < y) : x + 1 ≤ y := by
  subst x y
  have : a < b := by exact_mod_cast h
  have : a + 1 ≤ b := by omega
  exact_mod_cast this

theorem z_le (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  simp

theorem z_lt (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  simp

theorem z_eq (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  simp

theorem z_gap (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : x < y) : x + 1 ≤ y := by
  subst x y
  have : a < b := by exact_mod_cast h
  have : a + 1 ≤ b := by omega
  exact_mod_cast this

theorem yes (p q : Prop) (e : p ↔ q) (h : p) : q := e.mp h
theorem no (p q : Prop) (e : p ↔ q) (h : ¬p) : ¬q := e.not.mp h
theorem nnpos (p : Prop) (h : ¬¬p) : p := not_not.mp h
theorem ne_lt (x y : ℝ) (h : ¬ x = y) (p : x ≤ y) : x < y := lt_of_le_of_ne p h
theorem ne_gt (x y : ℝ) (h : ¬ x = y) (p : y ≤ x) : y < x := lt_of_le_of_ne p (Ne.symm h)

/-! Unit gaps. -/

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

theorem nWhole (a : ℕ) (x : ℝ) (e : (a : ℝ) = x) : Whole x :=
  ⟨a, by subst x; simp⟩

theorem zWhole (a : ℤ) (x : ℝ) (e : (a : ℝ) = x) : Whole x := ⟨a, e.symm⟩

theorem unitP (x : ℝ) (w : Whole x) (h : 0 < x) : 1 ≤ x := by
  obtain ⟨z, rfl⟩ := w
  have : 0 < z := by exact_mod_cast h
  exact_mod_cast show 1 ≤ z by omega

theorem unitN (x : ℝ) (w : Whole x) (h : x < 0) : x ≤ -1 := by
  obtain ⟨z, rfl⟩ := w
  have : z < 0 := by exact_mod_cast h
  exact_mod_cast show z ≤ -1 by omega

theorem twoP (x : ℝ) (w : Whole x) (h : 1 < x) : 1 + 1 ≤ x := by
  obtain ⟨z, rfl⟩ := w
  have : 1 < z := by exact_mod_cast h
  exact_mod_cast show 1 + 1 ≤ z by omega

theorem twoN (x : ℝ) (w : Whole x) (h : x < -1) : x ≤ -(1 + 1) := by
  obtain ⟨z, rfl⟩ := w
  have : z < -1 := by exact_mod_cast h
  exact_mod_cast show z ≤ -(1 + 1) by omega

end OAI.NumberTheory.HeckeWeil.Money.Translate
