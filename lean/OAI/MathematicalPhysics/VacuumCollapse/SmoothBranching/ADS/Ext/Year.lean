module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Exponents for a compact stage

For the 'ordinary' layers of the compact iteration (ADS breact etc.).
A Year is the menu together with the price transliterator `x` which
converts a power of X to an actual zoom valuation. All functions here
are dimensionless or expressed as actual valuations.

* `Rank`: layers ordered fastest to slowest.
* `Cell`: location of an ordinary packet within a year.
* Costs `p`, `P`, etc.
* Shelves `pen`, `aim` and other width allowances.

A pen means an ordinary packet of waves. The high-frequency carriers
and chirp geometry vary from pen to pen even within a layer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Request] [Design]

structure Year [Forecast] where
  menu : Menu
  x : ℝ
  pos : 0 < x

namespace Year

abbrev Rank := Fin 32
abbrev Color := Fin (c 50)

structure Cell where
  rank : Rank
  color : Color

theorem Cell.ext {a b : Cell} (hr : a.rank = b.rank) (hc : a.color = b.color) : a = b :=
  match a, b with
  | ⟨_, _⟩, ⟨_, _⟩ => congrArg₂ Cell.mk hr hc

namespace Cell

/-- Palette index (0-based). -/
def index (a : Cell) : ℕ := a.rank.val * c 50 + a.color.val

theorem index_lt_of_rank {a : Cell} {n : ℕ} (h : a.rank.val < n) : a.index < n * c 50 :=
  calc a.index
      < a.rank.val * c 50 + c 50 := Nat.add_lt_add_left a.color.isLt _
    _ = (a.rank.val + 1) * c 50 := (Nat.succ_mul ..).symm
    _ ≤ n * c 50 := Nat.mul_le_mul_right _ h

theorem index_lt (a : Cell) : a.index < 32 * c 50 :=
  index_lt_of_rank a.rank.isLt

theorem index_lt_index {a b : Cell} (h : a.rank < b.rank) : a.index < b.index :=
  (index_lt_of_rank h).trans_le (Nat.le_add_right ..)

theorem rank_le_index {a b : Cell} (h : a.index ≤ b.index) : a.rank ≤ b.rank :=
  not_lt.mp fun h' => (index_lt_index h').not_ge h

theorem index_inj : Function.Injective index := by
  intro a b h
  have hr := le_antisymm (rank_le_index h.le) (rank_le_index h.ge)
  rw [index, index, hr] at h
  exact Cell.ext hr (Fin.ext (Nat.add_left_cancel h))

instance : LinearOrder Cell := LinearOrder.lift' index index_inj
instance : Fintype Cell := .ofInjective (fun a => (a.rank, a.color)) fun _ _ h =>
  ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {a b : Cell}

theorem rank_le (h : a ≤ b) : a.rank ≤ b.rank := rank_le_index h

theorem lt_of_rank (h : a.rank < b.rank) : a < b := index_lt_index h

theorem lt_iff_color (h : a.rank = b.rank) : a < b ↔ a.color < b.color := by
  change a.index < b.index ↔ _
  rw [index, index, h, Nat.add_lt_add_iff_left]; rfl

theorem lt_iff : a < b ↔ a.rank < b.rank ∨ (a.rank = b.rank ∧ a.color < b.color) :=
  ⟨fun h => (rank_le h.le).lt_or_eq.imp_right fun e => ⟨e, (lt_iff_color e).mp h⟩,
   Or.rec lt_of_rank (fun e => (lt_iff_color e.1).mpr e.2)⟩

end Cell

variable [Forecast] (y : Year)

/-- Price scale factor for the new frequency. -/
abbrev f : ℝ := y.x * y.menu.ratio

theorem f_pos : 0 < y.f :=
  mul_pos y.pos (Nat.cast_pos.mpr <| Nat.zero_lt_one.trans y.menu.one_lt_ratio)

/-- Nominal wave price. -/
abbrev p (j : Rank) : ℝ := y.f * y.menu.v 234.5 * (10^32 : ℝ)^j.val

/-- Reduced price (e.g., special pens on L). -/
abbrev cheap (j : Rank) : ℝ := y.p j / 10^14

/-- Base price unit for plateaus on layers after L. -/
abbrev P (j : Rank) : ℝ := y.p j * 10^15

/-- Compact entrance price. -/
def entrance (j : Rank) : ℝ := if j = 0 then 54 * y.p j else 2 * y.P j

/-- Compact price at the start of the pass. -/
def start (j : Rank) : ℝ := if j = 0 then 52 * y.p j else y.P j

/-- Compact output price (input *next year's* Year). -/
def output (j : Rank) : ℝ := if j = 0 then 56 * y.p j else 10 * y.P j

/-- Price up to which we can run when targeting `output` (also in next prices). -/
def stop (j : Rank) : ℝ := if j = 0 then 57 * y.p j else 11 * y.P j

/-- Cap for the compact stage. -/
abbrev cap : ℝ := y.f * y.menu.v 241

/-- Allowance of the number of degrees. -/
abbrev depth : ℕ := y.menu.v 241.25

/-- Allowance of the number of correction steps per pass. -/
abbrev steps : ℕ := y.menu.v 241.5

/-- Resonance test limit. -/
abbrev tests : ℕ := y.menu.v 241.5

/-! ### Widths -/

/-- Conditioning fee. -/
abbrev η : ℝ := y.x / y.menu.v 244.9

/-- Coarse geometry allowance. -/
abbrev B0 : ℝ := y.x * c 100

/-- Wave allowance. -/
abbrev Bwave : ℝ := y.x * c 170

/-- Nominal tolerance. -/
abbrev tol : ℝ := y.x * c 180

/-- Width increment per correction. -/
abbrev step : ℝ := y.x / y.menu.v 242

theorem B0_pos : 0 < y.B0 := mul_pos y.pos <| Nat.cast_pos.mpr (c_pos (by decide))

/-- Shelf widths grow by a huge fixed factor. -/
@[no_expose] def shelf (i : ℕ) : ℝ := y.B0 * (c 110 : ℝ)^i

theorem shelf_formula (i : ℕ) : y.shelf i = y.B0 * (c 110 : ℝ)^i := by rw [shelf]

theorem shelf_zero : y.shelf 0 = y.B0 := by rw [shelf_formula, pow_zero, mul_one]

theorem shelf_mono : StrictMono y.shelf := by
  intro i j h
  have hc : 1 < c 110 := lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos) <|
    (Slot.lt_step _).trans_le (c_start (by decide))
  rw [shelf_formula, shelf_formula]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (Nat.one_lt_cast.mpr hc) h) y.B0_pos

theorem B0_le_shelf (i : ℕ) : y.B0 ≤ y.shelf i :=
  y.shelf_zero.ge.trans (y.shelf_mono.monotone (Nat.zero_le _))

theorem shelf_pos (i : ℕ) : 0 < y.shelf i :=
  y.B0_pos.trans_le (y.B0_le_shelf _)

theorem shelf_gap {i j : ℕ} (h : i < j) : y.shelf i * c 110 ≤ y.shelf j :=
  calc y.shelf i * c 110
      = y.shelf (i+1) := by rw [shelf_formula, shelf_formula, pow_succ, mul_assoc]
    _ ≤ y.shelf j := y.shelf_mono.monotone h

theorem shelf_top {i : ℕ} (hi : i < c 110) : y.shelf i < y.x * c 150 := by
  rw [shelf_formula, B0, mul_assoc]
  apply mul_lt_mul_of_pos_left _ y.pos
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt]
  calc c 100 * c 110 ^ i
      ≤ c 110 * c 110 ^ i := Nat.mul_le_mul_right _ <|
        (Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))
    _ = c 110 ^ (i+1) := (pow_succ' ..).symm
    _ ≤ c 110 ^ (c 110 + 2^4096) :=
      Nat.pow_le_pow_right (c_pos (by decide)) (hi.trans_le (Nat.le_add_right ..))
    _ < c 150 := (Slot.pow_step _).trans_le (c_step (by decide) (by decide) (by decide))

/-! ### Pages

One per pen, plus aiming and guard pages per rank. Within a page,
shelves are numbered 0 through 1048575.
-/

abbrev Page := Fin (32 * (c 50 + 2))

section
omit [Forecast]

theorem page_bnd (j : Rank) :
    (31 - j.val) * (c 50 + 2) + c 50 + 1 < 32 * (c 50 + 2) := by
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, Nat.add_assoc _ (c 50), Nat.add_assoc _ (_+1),
    ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def aimPage (j : Rank) : Page :=
  ⟨(31 - j.val) * (c 50 + 2), by have := page_bnd j; omega⟩

def guardPage (j : Rank) : Page :=
  ⟨(aimPage j).val + c 50 + 1, page_bnd j⟩

def penPage (a : Cell) : Page :=
  ⟨(aimPage a.rank).val + (c 50 - a.color.val), by
    have : (aimPage a.rank).val + c 50 + 1 < _ := page_bnd a.rank
    omega⟩

theorem aim_lt_pen (a : Cell) : aimPage a.rank < penPage a :=
  Nat.lt_add_of_pos_right <| Nat.sub_pos_of_lt a.color.isLt

theorem pen_lt_guard (a : Cell) : penPage a < guardPage a.rank :=
  Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.sub_le ..) _)

theorem aim_lt_guard (j : Rank) : aimPage j < guardPage j :=
  Nat.lt_succ_of_le (Nat.le_add_right ..)

theorem guard_lt_aim {i j : Rank} (h : i < j) : guardPage j < aimPage i := by
  change i.val < j.val at h
  show (31 - j.val) * (c 50 + 2) + c 50 + 1 < (31 - i.val) * (c 50 + 2)
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, Nat.add_assoc _ (c 50), Nat.add_assoc _ (_+1),
    ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem pen_anti : StrictAnti penPage := by
  intro a b h
  rcases Cell.lt_iff.mp h with h | ⟨h, k⟩
  · exact lt_trans (pen_lt_guard _) <| lt_trans (guard_lt_aim h) (aim_lt_pen _)
  · show (aimPage b.rank).val + (c 50 - b.color.val) < (aimPage a.rank).val + (c 50 - a.color.val)
    rw [h]
    change a.color.val < b.color.val at k
    exact Nat.add_lt_add_left (by omega) _

set_option exponentiation.threshold 4096 in
private theorem size_bound : 32 * (c 50 + 2) * 1048576 < c 110 := by
  have hb : 2^27 < c 50 := (Nat.pow_le_pow_right (by decide) (by decide : 27 ≤ 4096)).trans_lt
    ((Slot.base_step _).trans_le (c_start (by decide)))
  calc _ ≤ 67108864 * c 50 := by omega
       _ ≤ c 50 ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
       _ ≤ c 50 ^ (c 50 + 2^4096) :=
           Nat.pow_le_pow_right (by omega) ((by omega : 2 ≤ c 50).trans (Nat.le_add_right ..))
       _ < _ := (Slot.pow_step _).trans_le (c_step (by decide) (by decide) (by decide))

end

/-- Widths within a page (argument clamped to the last slot). -/
@[no_expose] def width (p : Page) (i : ℕ) : ℝ :=
  y.shelf (p.val * 1048576 + min i 1048575)

theorem width_formula (p : Page) (i : ℕ) :
    y.width p i = y.shelf (1048576 * p.val + min i 1048575) := by
  rw [width, Nat.mul_comm p.val]

abbrev pen (a : Cell) : ℕ → ℝ := y.width (penPage a)
abbrev aim (j : Rank) : ℕ → ℝ := y.width (aimPage j)
abbrev guardRate (j : Rank) : ℕ → ℝ := y.width (guardPage j)

theorem width_pos (p : Page) (i : ℕ) : 0 < y.width p i :=
  y.shelf_pos _

theorem width_bounds (p : Page) (i : ℕ) :
    y.B0 ≤ y.width p i ∧ y.width p i < y.x * c 150 := by
  refine ⟨y.B0_le_shelf _, y.shelf_top <| lt_trans ?_ size_bound⟩
  omega

theorem width_mono (p : Page) : Monotone (y.width p) :=
  fun _ _ h => y.shelf_mono.monotone <| Nat.add_le_add_left (min_le_min_right _ h) _

theorem width_gap (p : Page) (i j : ℕ) (h : i < j := by decide)
    (hi : i < 1048575 := by decide) : y.width p i * c 110 ≤ y.width p j :=
  y.shelf_gap (by omega)

theorem page_gap {p q : Page} (h : p < q) (i j : ℕ) : y.width p i * c 110 ≤ y.width q j := by
  change p.val < q.val at h
  exact y.shelf_gap (by omega)

theorem page_lt {p q : Page} (h : p < q) (i j : ℕ) : y.width p i < y.width q j := by
  change p.val < q.val at h
  exact y.shelf_mono (by omega)

end Year

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
