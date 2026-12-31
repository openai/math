module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles

/-!
# Rectangle grid
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
open Poles

/-- Rectangle grid axioms. -/
structure Rect {C : Ac.{0}} [Abel C] [Measured C] {α P : Type}
    [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] (g : Grid C (α → P)) : Prop where
  length (p) : len C (g.obj p) = vol p
  meet : g.Meet

namespace Rect
open Poles
variable {C : Ac.{0}} [Abel C] [Measured C]
  {α P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] [Finite α]
  {g : Grid C (α → P)} (R : g.Rect) {p q : α → P} {i : α} {u : P} {x : g.Space}

include R

theorem wire_zero (h : width (p i) ≤ 0) : g.wire p = ⊥ := by
  rw [wire_bot_iff, R.length]
  exact vol_vanish h

theorem width_pos (hx : x ∈ g.wire p) (hne : x ≠ 0) (i) : 0 < width (p i) := by
  by_contra! h
  rw [R.wire_zero h, AddSubgroup.mem_bot] at hx
  exact hne hx

theorem exists_ne (hp : ∀ i, 0 < width (p i)) : ∃ x ∈ g.wire p, x ≠ 0 := by
  by_contra! h
  have : g.wire p = ⊥ := bot_unique (fun _ hx => AddSubgroup.mem_bot.mpr (h _ hx))
  rw [wire_bot_iff, R.length] at this
  exact ((vol_pos_iff _).mpr hp).ne' this


omit [Finite α] in
theorem wire_inf (hx : x ∈ g.wire p) (hy : x ∈ g.wire q) : x ∈ g.wire (p ⊓ q) := by
  rw [R.meet]
  exact ⟨hx, hy⟩

/-- Nonzero overlap forces lower cover endpoint strictly below upper. -/
theorem cover_lt (hx : x ∈ g.wire p) (hy : x ∈ g.wire q) (hne : x ≠ 0) (i) :
    -(cover (q i)).2 < (cover (p i)).1 := by
  have h := (R.width_pos (R.wire_inf hx hy) hne i).trans_le (width_le_cover _)
  rw [Pi.inf_apply] at h
  rw [neg_lt_iff_pos_add]
  exact h.trans_le (add_le_add (cover_mono inf_le_left).1 (cover_mono inf_le_right).2)

open Function

/-- Split an interval wire at any point. -/
theorem wire_split [DecidableEq α] (p : α → P) (i) {a r b : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    g.wire (update p i (box (b, -a))) =
    g.wire (update p i (box (r, -a))) ⊔ g.wire (update p i (box (b, -r))) := by
  refine R.meet.wire_sup (update_mono <| box_mono ⟨hb, le_rfl⟩)
    (update_mono <| box_mono ⟨le_rfl, neg_le_neg ha⟩) ?_
  simp only [R.length]
  rw [vol_vanish (p := _ ⊓ _) (i := i), add_zero]
  · have := Fintype.ofFinite α
    let m := ∏ j ∈ Finset.univ.erase i, max (width (p j)) 0
    have h (s t : ℝ) (hst : s ≤ t) :
        vol (update p i (box (t, -s))) = (t - s) * m := by
      rw [vol_split _ i, update_self, width_box]
      change max (t - s) 0 * _ = _
      rw [max_eq_left (sub_nonneg.mpr hst)]
      refine congrArg _ (Finset.prod_congr rfl ?_)
      intro j hj
      rw [update_of_ne (Finset.mem_erase.mp hj).1]
    rw [h _ _ ha, h _ _ hb, h _ _ (ha.trans hb), ← add_mul, add_comm (r - a),
      sub_add_sub_cancel]
  · rw [Pi.inf_apply, update_self, update_self]
    apply (width_le_cover _).trans
    refine le_trans (add_le_add (cover_mono inf_le_left).1
      (cover_mono inf_le_right).2) ?_
    simp

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
