module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Half
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.NoncommProd

/-!
# Cubical tile projections
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Poles

/-- Positive tick size for a regular mesh. -/
structure Ruler where
  δ : ℝ
  pos : 0 < δ

namespace Ruler

variable (d : Ruler)

@[expose] def tick (k : ℤ) : ℝ := k * d.δ
@[expose] def slot (t : ℝ) : ℤ := ⌊t / d.δ⌋

theorem tick_succ (k) : d.tick (k + 1) = d.tick k + d.δ := by simp [tick, add_mul]

@[simp] theorem tick_zero : d.tick 0 = 0 := by simp [tick]
@[simp] theorem slot_zero : d.slot 0 = 0 := by simp [slot]

theorem tick_mono : Monotone d.tick :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) d.pos.le

theorem tick_le (k) : d.tick k ≤ d.tick (k + 1) := d.tick_mono (by omega)

theorem slot_mono : Monotone d.slot :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h d.pos.le)

theorem le_slot {t k} : k ≤ d.slot t ↔ d.tick k ≤ t :=
  Int.le_floor.trans (le_div_iff₀ d.pos)

theorem slot_lt {t k} : d.slot t < k ↔ t < d.tick k :=
  Int.floor_lt.trans (div_lt_iff₀ d.pos)

theorem tick_slot_le (t) : d.tick (d.slot t) ≤ t := d.le_slot.mp le_rfl

theorem lt_tick (t) : t < d.tick (d.slot t + 1) := d.slot_lt.mp (by omega)

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

@[expose] def span (k : ℤ) : P :=
  box (d.tick (k + 1), -d.tick k)

@[expose] def cube {α : Type} (z : α → ℤ) (i : α) : P :=
  d.span (z i)

end Ruler

namespace Grid.Rect

variable {C : Ac.{0}} [Abel C] [Measured C]
  {α P : Type} [Fintype α] [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {g : Grid C (α → P)} (R : g.Rect) (d : Ruler) {p : α → P}
  {x : g.Space}

@[expose] def bar (i : α) (k : ℤ) : g.Space →+ g.Space :=
  R.cell i (d.tick k) (d.tick (k + 1))

theorem eq_zero_bars (i) (h : ∀ k, R.bar d i k x = 0) : x = 0 := by
  have he k : R.head i (d.tick (k + 1)) x = R.head i (d.tick k) x :=
    sub_eq_zero.mp (h k)
  have : ∃ p, x ∈ g.wire p := g.exists_incl x
  obtain ⟨p, hp⟩ := this
  have hz (k) : R.head i (d.tick k) x = 0 := by
    induction k using Int.inductionOn' (b := d.slot (-(cover (p i)).2)) with
    | zero => exact R.head_eq_zero (mem_above.mpr ⟨p, le_neg.mpr (d.tick_slot_le _), hp⟩)
    | succ _ _ ih => exact (he _).trans ih
    | pred _ _ ih => rw [← he, sub_add_cancel]; exact ih
  exact (R.head_eq_self (i := i) (mem_below.mpr ⟨p, (d.lt_tick _).le, hp⟩)).symm.trans (hz _)

theorem bar_wire (i k) (hx : x ∈ g.wire p)
    {q} (hi : d.span k ≤ q i) (hq : ∀ j, j ≠ i → p j ≤ q j) :
    R.bar d i k x ∈ g.wire q :=
  R.cell_wire (d.tick_le _) hx hi hq

theorem bar_cube {z} (hx : x ∈ g.wire (d.cube z)) (i k) :
    R.bar d i k x = if z i = k then x else 0 := by
  split
  · subst k
    rw [bar, cell, AddMonoidHom.sub_apply,
        R.head_eq_self (mem_below.mpr ⟨_, ?_, hx⟩), R.head_eq_zero (mem_above.mpr ⟨_, ?_, hx⟩), sub_zero]
    all_goals simp [Ruler.cube, Ruler.span]
  · by_contra h
    obtain ⟨ha, hb⟩ := R.cell_support (d.tick_le _) hx h
    simp only [Ruler.cube, Ruler.span, cover_box, neg_neg] at ha hb
    have := d.tick_mono.reflect_lt ha
    have := d.tick_mono.reflect_lt hb
    omega

private def slab (s : Finset α) (z : α → ℤ) : AddMonoid.End g.Space :=
  s.noncommProd (fun i => R.bar d i (z i)) fun _ _ _ _ h =>
    AddMonoidHom.ext fun x => R.cell_comm h _ _ _ _ x

private theorem slab_insert [DecidableEq α] {i s} (hi : i ∉ s) (z x) :
    R.slab d (insert i s) z x = R.bar d i (z i) (R.slab d s z x) :=
  DFunLike.congr_fun (Finset.noncommProd_insert_of_notMem _ _ _ _ hi) x

set_option backward.isDefEq.respectTransparency.types false in
private theorem slab_empty (z x) : R.slab d ∅ z x = x := by simp [slab]

private theorem slab_bar {i s} (hi : i ∈ s) {z}
    (hx : R.bar d i (z i) x = 0) : R.slab d s z x = 0 := by
  classical
  erw [← Finset.insert_erase hi, slab,
      Finset.noncommProd_insert_of_notMem' _ _ _ _ (Finset.notMem_erase _ _)]
  change R.slab d (s.erase i) z (R.bar d i (z i) x) = 0
  rw [hx, map_zero]

private theorem slab_detect (s) (h : ∀ z, R.slab d s z x = 0) : x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [slab_empty] using h (fun _ => 0)
  | @insert i s hi ih =>
    apply ih
    intro z
    apply R.eq_zero_bars d i
    intro k
    have e : R.slab d s (Function.update z i k) = R.slab d s z := by
      unfold slab
      apply Finset.noncommProd_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    simpa only [slab_insert R d hi, Function.update_self, e]
      using h (Function.update z i k)

private theorem slab_cube_self (s) {z} (hx : x ∈ g.wire (d.cube z)) :
    R.slab d s z x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact R.slab_empty ..
  | @insert i s hi ih => rw [slab_insert R d hi, ih, bar_cube R d hx, ite_eq_left rfl]

/-- The projection associated to a grid tile index. -/
def tile (z : α → ℤ) : g.Space →+ g.Space :=
  R.slab d Finset.univ z

set_option backward.isDefEq.respectTransparency.types false in
theorem tile_wire (z x) : R.tile d z x ∈ g.wire (d.cube z) := by
  classical
  obtain ⟨p, y, rfl⟩ := g.exists_incl x
  let q (s : Finset α) (j : α) := if j ∈ s then d.cube z j else p j
  have h (s) : R.slab d s z (g.incl p y) ∈ g.wire (q s) := by
    induction s using Finset.induction_on with
    | empty => simp [q, slab_empty]
    | @insert i s hi ih =>
      rw [slab_insert R d hi]
      apply R.bar_wire d _ _ ih
      · simp [q, Ruler.cube]
      · intro j hj
        simp [q, hj]
  rw [show d.cube z = q Finset.univ by funext; simp [q]]
  exact h Finset.univ

theorem eq_zero_tiles (h : ∀ z, R.tile d z x = 0) : x = 0 := R.slab_detect d _ h

theorem tile_support (hx : x ∈ g.wire p) {z} (hne : R.tile d z x ≠ 0) (i) :
    d.tick (z i) < (cover (p i)).1 ∧ -(cover (p i)).2 < d.tick (z i + 1) :=
  R.cell_support (d.tick_le _) hx fun h => hne (R.slab_bar d (Finset.mem_univ i) h)

theorem tile_cube [DecidableEq (α → ℤ)] {z} (hx : x ∈ g.wire (d.cube z)) (w) :
    R.tile d w x = if z = w then x else 0 := by
  split
  · subst w
    exact R.slab_cube_self d _ hx
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply R.slab_bar d (Finset.mem_univ i)
    rw [bar_cube R d hx, ite_eq_right hi]

theorem sum_tile {s : Finset (α → ℤ)} (hs : ∀ z, R.tile d z x ≠ 0 → z ∈ s) :
    ∑ z ∈ s, R.tile d z x = x := by
  classical
  rw [← sub_eq_zero]
  apply R.eq_zero_tiles d
  intro w
  rw [map_sub, map_sum, sub_eq_zero]
  simp_rw [R.tile_cube d (R.tile_wire d _ x) w]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hw
    exact (not_ne_iff.mp (mt (hs w) hw)).symm

end Grid.Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
