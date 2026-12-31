module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Dyadic grid

The grid for digital memories on spectra; see Vi–Vk, Vg.
`edge`, `tile`, `pitch` are exponent rates/year for radius, width,
and peak spacing, chosen integer multiples of log 2 in the sense
that the scales are literal powers of two to these rates times year,
inverted. Compare `Calendar.b` (wavelength rate divided by 256).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

public section

noncomputable section

structure Grid where
  b : ℕ
  edge : ℕ
  tile : ℕ
  pitch : ℕ
  b_pos : 0 < b
  edge_pos : 0 < edge
  edge_le : edge ≤ 64 * b
  tile_ge : 224 * b ≤ tile
  tile_lt : tile < pitch
  pitch_lt : pitch < 256 * b

namespace Grid

variable (x : Grid)

/-! ## Scales and tile coordinates -/

def half (y : ℕ) : ℕ := 2 ^ ((x.tile - x.edge) * y)

/-- Width ratio from year to year. -/
def d : ℕ := 2 ^ x.tile

/-- New radius in old tiles, for positive years. -/
def inner (y : ℕ) : ℕ := 2 ^ ((x.tile - x.edge) * y - x.edge)

lemma half_eq (y) : x.half y = 2 ^ ((x.tile - x.edge) * y) := by
  rfl

lemma d_eq : x.d = 2 ^ x.tile := by
  rfl

lemma inner_eq (y) : x.inner y = 2 ^ ((x.tile - x.edge) * y - x.edge) := by
  rfl

attribute [local irreducible] half d inner

@[expose] section

def count (y : ℕ) : ℕ := 2 * x.half y

/-- First old tile in the new band, for positive years. -/
def offset (y : ℕ) : ℕ := x.half y - x.inner y

def radius (y : ℕ) : ℝ := (2 ^ (x.edge * y))⁻¹

def width (y : ℕ) : ℝ := (2 ^ (x.tile * y))⁻¹

def spacing (y : ℕ) : ℝ := (2 ^ (x.pitch * y))⁻¹

/-- Left point of tile i (original band tiles `0` through `count y - 1`). -/
def point (y : ℕ) (i : ℤ) : ℝ := 1 - x.radius y + i * x.width y

def index (y : ℕ) (q : ℝ) : ℤ := ⌊(q - (1 - x.radius y)) / x.width y⌋

end

lemma edge_le_gap : x.edge ≤ x.tile - x.edge := by
  have := x.edge_le
  have := x.tile_ge
  omega

lemma edge_lt_tile : x.edge < x.tile := Nat.lt_of_sub_pos (x.edge_pos.trans_le x.edge_le_gap)

lemma d_pos : 0 < x.d := by rw [d_eq]; exact pow_pos (by decide) _

lemma half_pos (y) : 0 < x.half y := by rw [half_eq]; exact pow_pos (by decide) _

lemma inner_pos (y) : 0 < x.inner y := by rw [inner_eq]; exact pow_pos (by decide) _

lemma count_pos (y) : 0 < x.count y := Nat.mul_pos (by decide) (x.half_pos y)

lemma radius_pos (y) : 0 < x.radius y := inv_pos.mpr (pow_pos zero_lt_two _)

lemma width_pos (y) : 0 < x.width y := inv_pos.mpr (pow_pos zero_lt_two _)

lemma spacing_pos (y) : 0 < x.spacing y := inv_pos.mpr (pow_pos zero_lt_two _)

lemma count_eq (y) : x.count y = 2 ^ ((x.tile - x.edge) * y + 1) := by
  rw [count, half_eq, pow_succ']

lemma radius_eq (y) : x.radius y = x.half y * x.width y := by
  rw [radius, half_eq, width, ← div_eq_mul_inv, inv_eq_one_div,
    div_eq_div_iff (pow_pos zero_lt_two _).ne' (pow_pos zero_lt_two _).ne',
    Nat.cast_pow, Nat.cast_ofNat, one_mul, ← pow_add, ← add_mul,
    Nat.sub_add_cancel x.edge_lt_tile.le]

lemma width_eq (y) : x.width y = (2 ^ ((x.pitch - x.tile) * y)) * x.spacing y := by
  rw [width, spacing, ← div_eq_mul_inv, inv_eq_one_div,
    div_eq_div_iff (pow_pos zero_lt_two _).ne' (pow_pos zero_lt_two _).ne',
    one_mul, ← pow_add, ← add_mul, Nat.sub_add_cancel x.tile_lt.le]

lemma point_zero (y) : x.point y 0 = 1 - x.radius y := by
  rw [point, Int.cast_zero, zero_mul, add_zero]

lemma point_half (y) : x.point y (x.half y) = 1 := by
  rw [point, Int.cast_natCast, ← x.radius_eq, sub_add_cancel]

lemma point_count (y) : x.point y (x.count y) = 1 + x.radius y := by
  rw [point, Int.cast_natCast, count, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
    ← x.radius_eq, two_mul, ← add_assoc, sub_add_cancel]

lemma point_add (y i j) :
    x.point y (i + j) = x.point y i + j * x.width y := by
  rw [point, point, Int.cast_add, add_mul, ← add_assoc]

lemma point_add_one (y i) : x.point y (i + 1) = x.point y i + x.width y := by
  rw [point_add, Int.cast_one, one_mul]

lemma point_strictMono (y) : StrictMono (x.point y) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (x.width_pos y)) _

lemma le_index_iff {y i q} : i ≤ x.index y q ↔ x.point y i ≤ q := by
  rw [index, Int.le_floor, le_div_iff₀ (x.width_pos y), le_sub_iff_add_le', point]

lemma index_lt_iff {y i q} : x.index y q < i ↔ q < x.point y i :=
  lt_iff_lt_of_le_iff_le x.le_index_iff

lemma index_eq_iff {y i q} :
    x.index y q = i ↔ x.point y i ≤ q ∧ q < x.point y (i + 1) := by
  rw [← le_index_iff, ← index_lt_iff, Int.lt_add_one_iff, ← ge_antisymm_iff]

lemma point_index_le (y q) : x.point y (x.index y q) ≤ q := x.le_index_iff.mp le_rfl

lemma lt_point_next (y q) : q < x.point y (x.index y q + 1) := x.index_lt_iff.mp (lt_add_one _)

lemma index_point (y i) : x.index y (x.point y i) = i :=
  x.index_eq_iff.mpr ⟨le_rfl, x.point_strictMono y (lt_add_one _)⟩

lemma index_add (y q) (j : ℤ) : x.index y (q + j * x.width y) = x.index y q + j := by
  rw [index, index, add_sub_right_comm, add_div,
    mul_div_cancel_right₀ _ (x.width_pos y).ne', Int.floor_add_intCast]

/-! ## Nesting -/

lemma d_mul_width_succ (y) : x.d * x.width (y + 1) = x.width y := by
  rw [width, width, ← div_eq_mul_inv, inv_eq_one_div,
    div_eq_div_iff (pow_pos zero_lt_two _).ne' (pow_pos zero_lt_two _).ne',
    d_eq, Nat.cast_pow, Nat.cast_ofNat, one_mul, ← pow_add, mul_add_one, add_comm]

lemma inner_le (y) : x.inner y ≤ x.half y := by
  rw [inner_eq, half_eq]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

lemma offset_add (y) : x.offset y + x.inner y = x.half y :=
  Nat.sub_add_cancel (x.inner_le y)

lemma offset_add_twice_le (y) : x.offset y + 2 * x.inner y ≤ x.count y := by
  rw [two_mul, ← add_assoc, offset_add, count, two_mul]
  exact Nat.add_le_add_left (x.inner_le y) _

section

variable {y : ℕ} (hy : 0 < y)
include hy

lemma half_succ : x.half (y + 1) = x.inner y * x.d := by
  rw [half_eq, inner_eq, d_eq, ← pow_add, mul_add_one]
  congr 1
  have := x.edge_le_gap.trans (Nat.le_mul_of_pos_right _ hy)
  have := x.edge_lt_tile
  omega

lemma count_succ : x.count (y + 1) = (2 * x.inner y) * x.d := by
  rw [count, x.half_succ hy, mul_assoc]

lemma radius_succ : x.radius (y + 1) = x.inner y * x.width y := by
  rw [radius_eq, x.half_succ hy, Nat.cast_mul, mul_assoc, d_mul_width_succ]

lemma point_offset : x.point y (x.offset y) = 1 - x.radius (y + 1) := by
  rw [point, Int.cast_natCast, offset, Nat.cast_sub (x.inner_le y), sub_mul,
    ← radius_eq, ← x.radius_succ hy, sub_add_sub_cancel]

lemma point_offset_add (i : ℤ) :
    x.point y (x.offset y + i) = x.point (y + 1) (i * x.d) := by
  rw [point_add, x.point_offset hy, point, Int.cast_mul, Int.cast_natCast,
    mul_assoc, d_mul_width_succ]

lemma index_of_succ (q) :
    x.index y q = x.offset y + x.index (y + 1) q / x.d := by
  apply sub_eq_iff_eq_add'.mp
  apply eq_of_forall_le_iff
  intro i
  rw [le_sub_iff_add_le', le_index_iff, x.point_offset_add hy, ← le_index_iff,
    Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr x.d_pos)]

end

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
