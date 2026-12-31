module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.Machine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Cylinder intervals

Words are represented just by their closed sample interval and terminal
state. We provide composition, geometry and readout identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped StableAttractors.Price

open Set
open scoped Classical

variable (M : Machine)

structure Tile where
  left : ℝ
  width : ℝ
  pos : 0 < width
  state : M.state

namespace Tile

variable {M} (u v : M.Tile)

def right := u.left + u.width

def cell := Icc u.left u.right

def into (x : ℝ) := u.left + u.width * x

/-- Composing tiles; place the second interval inside the first. -/
def join : M.Tile :=
  ⟨u.into v.left, u.width * v.width, mul_pos u.pos v.pos, v.state⟩

lemma left_lt : u.left < u.right := lt_add_of_pos_right _ u.pos

lemma left_mem : u.left ∈ u.cell := ⟨le_rfl, u.left_lt.le⟩
lemma right_mem : u.right ∈ u.cell := ⟨u.left_lt.le, le_rfl⟩

lemma strictMono : StrictMono u.into :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h u.pos) _

lemma zero : u.into 0 = u.left := by rw [into, mul_zero, add_zero]
lemma one : u.into 1 = u.right := by rw [into, mul_one, right]

lemma into_iff {x : ℝ} : u.into x ∈ u.cell ↔ x ∈ Icc 0 1 := by
  rw [cell, ← u.zero, ← u.one, mem_Icc, u.strictMono.le_iff_le, u.strictMono.le_iff_le, mem_Icc]

lemma exists_into {x : ℝ} (hx : x ∈ u.cell) : ∃ y ∈ Icc 0 1, u.into y = x := by
  have : u.into ((x-u.left)/u.width) = x := by
    rw [into, mul_div_cancel₀ _ u.pos.ne', add_sub_cancel]
  exact ⟨_, u.into_iff.mp (this.symm ▸ hx), this⟩

lemma join_width : (u.join v).width = u.width * v.width := rfl
lemma join_state : (u.join v).state = v.state := rfl
lemma join_left : (u.join v).left = u.into v.left := rfl

lemma join_into (x : ℝ) : (u.join v).into x = u.into (v.into x) := by
  rw [into, join_left, join_width, into, into, into, mul_add, ← mul_assoc, add_assoc]

lemma join_right : (u.join v).right = u.into v.right := by
  rw [← one, join_into, one]

lemma join_cell {x : ℝ} : u.into x ∈ (u.join v).cell ↔ x ∈ v.cell := by
  rw [cell, join_left, join_right, mem_Icc, u.strictMono.le_iff_le, u.strictMono.le_iff_le, cell,
    mem_Icc]

lemma join_subset (h : v.cell ⊆ Icc 0 1) : (u.join v).cell ⊆ u.cell := by
  rw [cell, join_left, join_right]
  exact Icc_subset_Icc (u.into_iff.mpr (h v.left_mem)).1 (u.into_iff.mpr (h v.right_mem)).2

lemma ext {u v : M.Tile} (h : u.left = v.left) (h' : u.width = v.width)
    (h'' : u.state = v.state) : u = v := by
  cases u
  cases v
  cases h
  cases h'
  cases h''
  rfl

lemma join_injective : Function.Injective u.join := by
  intro v w h
  have hl := congrArg left h
  have hw := congrArg width h
  have hs := congrArg state h
  exact ext (u.strictMono.injective hl) (mul_left_cancel₀ u.pos.ne' hw) hs

lemma join_assoc (w : M.Tile) : (u.join v).join w = u.join (v.join w) :=
  ext (u.join_into v _) (mul_assoc ..) rfl

end Tile

def full (a : M.state) : M.Tile := ⟨0, 1, one_pos, a⟩

def digit (a : M.state) (i : ℕ) : M.Tile where
  left := (M.step a).cut i
  width := if i < (M.step a).size then (M.step a).width i else 1
  pos := by split; exact (M.step a).width_pos ‹_›; exact one_pos
  state := (M.step a).child i

def tiles (a : M.state) : ℕ → Finset M.Tile
  | 0 => {M.full a}
  | n+1 => (Finset.range (M.step a).size).biUnion fun i =>
      (tiles ((M.step a).child i) n).image (M.digit a i).join

/-- Cost increment on a tile. -/
def gain (a : M.state) (w : M.Tile) := M.score w.state - M.score a

variable {M} {a : M.state} {i n : ℕ} {w : M.Tile}

lemma gain_join (a : M.state) (u v : M.Tile) :
    M.gain a (u.join v) = M.gain a u + M.gain u.state v := by
  rw [gain, Tile.join_state, gain, gain, add_comm, sub_add_sub_cancel]

lemma full_into (a : M.state) (x : ℝ) : (M.full a).into x = x := by
  simp [Tile.into, full]

lemma full_cell (a : M.state) : (M.full a).cell = Icc 0 1 := by
  simp [Tile.cell, full, Tile.right]

lemma digit_width (hi : i < (M.step a).size) : (M.digit a i).width = (M.step a).width i :=
  ite_eq_left hi

lemma digit_right (hi : i < (M.step a).size) :
    (M.digit a i).right = (M.step a).cut (i+1) := by
  rw [Tile.right, digit_width hi, Branch.width]
  exact add_sub_cancel ..

lemma digit_into (hi : i < (M.step a).size) (x : ℝ) :
    (M.digit a i).into x = (M.step a).into i x := by
  rw [Tile.into, digit_width hi]
  rfl

lemma digit_subset (hi : i < (M.step a).size) : (M.digit a i).cell ⊆ Icc 0 1 := by
  rw [Tile.cell, digit_right hi]
  exact Icc_subset_Icc ((M.step a).cut_nonneg hi.le) ((M.step a).cut_le hi)

lemma mem_tiles_zero : w ∈ M.tiles a 0 ↔ w = M.full a := by
  rw [tiles, Finset.mem_singleton]

lemma mem_tiles_succ :
    w ∈ M.tiles a (n+1) ↔
    ∃ i < (M.step a).size, ∃ v ∈ M.tiles ((M.step a).child i) n, (M.digit a i).join v = w := by
  simp only [tiles, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

lemma cell_subset (h : w ∈ M.tiles a n) : w.cell ⊆ Icc 0 1 := by
  induction n generalizing a w with
  | zero => rw [mem_tiles_zero.mp h, full_cell]
  | succ n ih =>
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_tiles_succ.mp h
    exact (Tile.join_subset _ _ (ih hv)).trans (digit_subset hi)

lemma join_mem (h : w ∈ M.tiles a n) {v : M.Tile} {k : ℕ} (hv : v ∈ M.tiles w.state k) :
    w.join v ∈ M.tiles a (n+k) := by
  induction n generalizing a w with
  | zero =>
    obtain rfl := mem_tiles_zero.mp h
    have e : (M.full a).join v = v := Tile.ext (full_into ..) (one_mul _) rfl
    rw [e, zero_add]
    exact hv
  | succ n ih =>
    obtain ⟨i, hi, u, hu, rfl⟩ := mem_tiles_succ.mp h
    rw [Tile.join_assoc, Nat.succ_add]
    exact mem_tiles_succ.mpr ⟨i, hi, u.join v, ih hu hv, rfl⟩

lemma covers (M : Machine) (a : M.state) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ w ∈ M.tiles a n, x ∈ w.cell := by
  induction n generalizing a x with
  | zero => exact ⟨_, mem_tiles_zero.mpr rfl, by rwa [full_cell]⟩
  | succ n ih =>
    obtain ⟨i, hi, y, hy, rfl⟩ := (M.step a).exists_into hx
    obtain ⟨v, hv, hyv⟩ := ih ((M.step a).child i) hy
    exact ⟨_, mem_tiles_succ.mpr ⟨i, hi, v, hv, rfl⟩, by rwa [← digit_into hi, Tile.join_cell]⟩

private lemma digit_before {i j : ℕ} (lt : i < j) (hj : j < (M.step a).size)
    {u v : M.Tile} (hu : u ∈ M.tiles ((M.step a).child i) n)
    (hv : v ∈ M.tiles ((M.step a).child j) n) :
    ((M.digit a i).join u).right ≤ ((M.digit a j).join v).left := by
  calc
    _ ≤ (M.digit a i).right :=
      ((M.digit a i).join_subset _ (cell_subset hu) (Tile.right_mem _)).2
    _ ≤ (M.digit a j).left := by
      rw [digit_right (lt.trans hj)]
      exact (M.step a).cut_mono lt hj.le
    _ ≤ _ :=
      ((M.digit a j).join_subset _ (cell_subset hv) (Tile.left_mem _)).1

lemma apart {u v : M.Tile} (hu : u ∈ M.tiles a n) (hv : v ∈ M.tiles a n) (h : u ≠ v) :
    u.right ≤ v.left ∨ v.right ≤ u.left := by
  induction n generalizing a u v with
  | zero => exact (h ((mem_tiles_zero.mp hu).trans (mem_tiles_zero.mp hv).symm)).elim
  | succ n ih =>
    obtain ⟨i, hi, u, hu', rfl⟩ := mem_tiles_succ.mp hu
    obtain ⟨j, hj, v, hv', rfl⟩ := mem_tiles_succ.mp hv
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact .inl (digit_before lt hj hu' hv')
    · simp only [Tile.join_left, Tile.join_right, (M.digit a i).strictMono.le_iff_le]
      exact ih hu' hv' (ne_of_apply_ne _ h)
    · exact .inr (digit_before gt hi hv' hu')

lemma sum_tiles_succ (f : M.Tile → ℝ) :
    ∑ w ∈ M.tiles a (n+1), f w =
      ∑ i ∈ Finset.range (M.step a).size, ∑ v ∈ M.tiles ((M.step a).child i) n,
        f ((M.digit a i).join v) := by
  rw [tiles, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => Finset.sum_image (M.digit a i).join_injective.injOn)
  · intro i hi j hj ne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hw'
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := digit_before lt (Finset.mem_range.mp hj) hu hv
      rw [he] at this
      exact (Tile.left_lt _).not_ge this
    · have := digit_before lt (Finset.mem_range.mp hi) hv hu
      rw [he] at this
      exact (Tile.left_lt _).not_ge this

lemma read_tile (hw : w ∈ M.tiles a n) (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    M.read a (n+k) (w.into x) = M.read w.state k x := by
  induction n generalizing a w with
  | zero =>
    rw [mem_tiles_zero.mp hw, Nat.zero_add, full_into]
    rfl
  | succ n ih =>
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_tiles_succ.mp hw
    rw [Tile.join_into, digit_into hi, Nat.succ_add,
      M.read_succ _ _ hi _ _ (cell_subset hv (v.into_iff.mpr hx)), ih hv]
    rfl

/-! ## Uniform bounds -/

variable (M)

/-- A fixed lower bound on single-step widths (also on one minus width). -/
def p : ℝ := M.widths.choose

lemma p_pos : 0 < M.p := M.widths.choose_spec.1

lemma width_bound (a : M.state) {i : ℕ} (hi : i < (M.step a).size) :
    (M.step a).width i ∈ Icc M.p (1-M.p) := M.widths.choose_spec.2 a i hi

lemma p_lt : M.p < 1 := by
  obtain ⟨a⟩ := M.inhabited
  obtain ⟨h,h'⟩ := M.width_bound a (M.step a).size_pos
  exact (h.trans h').trans_lt (sub_lt_self _ M.p_pos)

lemma q_pos : 0 < 1 - M.p := sub_pos.mpr M.p_lt

lemma q_lt : 1 - M.p < 1 := sub_lt_self _ M.p_pos

variable {M}

lemma tile_bounds (hw : w ∈ M.tiles a n) :
    w.width ∈ Icc (M.p^n) ((1-M.p)^n) := by
  induction n generalizing a w with
  | zero =>
    rw [mem_tiles_zero.mp hw, pow_zero, pow_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_tiles_succ.mp hw
    obtain ⟨hl, hu⟩ := M.width_bound a hi
    rw [Tile.join_width, digit_width hi, pow_succ', pow_succ']
    exact ⟨mul_le_mul hl (ih hv).1 (pow_nonneg M.p_pos.le _) (M.p_pos.le.trans hl),
      mul_le_mul hu (ih hv).2 v.pos.le M.q_pos.le⟩

/-- A common constant for readout bounds. -/
def C (M : Machine) : ℝ := 1 + |M.score_step.choose| + 2 * |M.read_zero.choose|

lemma C_pos (M : Machine) : 0 < M.C := by unfold C; price only

lemma read_close (hw : w ∈ M.tiles a n) {x : ℝ} (hx : x ∈ w.cell) :
    |M.read a n x - M.score w.state| ≤ M.C := by
  obtain ⟨y, hy, rfl⟩ := w.exists_into hx
  have e := read_tile hw 0 hy
  rw [Nat.add_zero] at e
  rw [e]
  exact (M.read_zero.choose_spec _ _ hy).trans (by unfold C; price only)

lemma read_step (M : Machine) (a : M.state) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |M.read a (n+1) x - M.read a n x| ≤ M.C := by
  obtain ⟨w, hw, hxw⟩ := M.covers a n hx
  obtain ⟨y, hy, rfl⟩ := w.exists_into hxw
  have e := read_tile hw 0 hy
  rw [Nat.add_zero] at e
  rw [e, read_tile hw _ hy]
  obtain ⟨i, hi, z, hz, rfl⟩ := (M.step w.state).exists_into hy
  rw [M.read_succ _ _ hi _ _ hz]
  unfold C
  price only [M.read_zero.choose_spec w.state _ hy, M.score_step.choose_spec _ _ hi,
    M.read_zero.choose_spec ((M.step w.state).child i) _ hz]

lemma read_steps (M : Machine) (a : M.state) (n k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |M.read a (n+k) x - M.read a n x| ≤ M.C * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ M.C, ← Nat.add_assoc]
    exact (abs_sub_le ..).trans (add_le_add (M.read_step a (n+k) hx) ih)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine
