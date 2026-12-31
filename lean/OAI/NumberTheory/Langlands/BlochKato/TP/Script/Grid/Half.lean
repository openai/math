module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Rect

/-!
# Prefix and cell projections on rectangle grids

The whole space is sliced by the budget-axis coordinate. Projection at a cut
has range the union of wires with upper endpoint ≤ cut, and kernel the union
with lower endpoint ≥ cut. Disjointness here is a consequence of grid meets
and vanishing of wires of nonpositive width.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open Poles

variable {C : Ac.{0}} [Abel C]
  {α P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  (g : Grid C (α → P))

private def unionSubgroup (h : (α → P) → Prop) (hne : ∃ p, h p)
    (hsup : ∀ p q, h p → h q → h (p ⊔ q)) : AddSubgroup g.Space where
  carrier := {x | ∃ p, h p ∧ x ∈ g.wire p}
  zero_mem' :=
    let ⟨p, hp⟩ := hne
    ⟨p, hp, AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
    exact ⟨p ⊔ q, hsup _ _ hp hq, add_mem (g.wire_mono le_sup_left hx)
      (g.wire_mono le_sup_right hy)⟩
  neg_mem' := by
    rintro _ ⟨p, hp, hx⟩
    exact ⟨p, hp, neg_mem hx⟩

private theorem sup_cover (p q : P) : cover (p ⊔ q) = cover p ⊔ cover q := by
  apply eq_of_forall_ge_iff
  simp [cover_le]

/-- Prefix through `r`. -/
def below (i : α) (r : ℝ) :=
  g.unionSubgroup (fun p => (cover (p i)).1 ≤ r)
    ⟨fun _ => point r, by simp⟩
    fun _ _ hp hq => by rw [Pi.sup_apply, sup_cover]; exact sup_le hp hq

/-- Suffix starting at `r`. -/
def above (i : α) (r : ℝ) :=
  g.unionSubgroup (fun p => (cover (p i)).2 ≤ -r)
    ⟨fun _ => point r, by simp⟩
    fun _ _ hp hq => by rw [Pi.sup_apply, sup_cover]; exact sup_le hp hq

variable {g} {x y : g.Space} {i : α} {a r b : ℝ}

theorem mem_below : x ∈ g.below i r ↔ ∃ p, (cover (p i)).1 ≤ r ∧ x ∈ g.wire p := Iff.rfl

theorem mem_above : x ∈ g.above i r ↔ ∃ p, (cover (p i)).2 ≤ -r ∧ x ∈ g.wire p := Iff.rfl

theorem below_mono : Monotone (g.below i) := by
  rintro _ _ h _ ⟨p, hp, hx⟩
  exact ⟨p, hp.trans h, hx⟩

theorem above_anti : Antitone (g.above i) := by
  rintro _ _ h _ ⟨p, hp, hx⟩
  exact ⟨p, hp.trans (neg_le_neg h), hx⟩

variable (g)

/-- Preserve budgets on axes other than `i`. -/
def wide (i : α) (p : α → P) :=
  g.unionSubgroup (fun q => ∀ j, j ≠ i → q j ≤ p j)
    ⟨p, fun _ _ => le_rfl⟩
    fun _ _ h k j hj => sup_le (h j hj) (k j hj)

variable {g} {p : α → P}

omit [Module ℝ P] [Poles P] in
theorem mem_wide : x ∈ g.wide i p ↔ ∃ q, (∀ j, j ≠ i → q j ≤ p j) ∧ x ∈ g.wire q := Iff.rfl

omit [Module ℝ P] [Poles P] in
theorem wire_le_wide : g.wire p ≤ g.wide i p := fun _ hx => ⟨p, fun _ _ => le_rfl, hx⟩

namespace Rect

open Function
variable [Measured C] [Finite α] (R : g.Rect)
include R

theorem gap (hx : x ∈ g.below i r) (hx' : x ∈ g.above i r) : x = 0 := by
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨q, hq, hx'⟩ := hx'
  by_contra h
  exact (R.cover_lt hx hx' h i).not_ge (hp.trans (le_neg.mpr hq))

private theorem exists_below_wide (hx : x ∈ g.wire p) (i r) :
    ∃ y ∈ g.wide i p, y ∈ g.below i r ∧ x - y ∈ g.above i r := by
  classical
  let b := max r (cover (p i)).1
  let a := -(max (-r) (cover (p i)).2)
  have ha : a ≤ r := neg_le.mp (le_max_left ..)
  have hb : r ≤ b := le_max_left ..
  have hp : p ≤ update p i (box (b, -a)) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, ← cover_le]
      unfold a
      rw [neg_neg]
      exact ⟨le_max_right .., le_max_right ..⟩
    · rw [update_of_ne h]
  have hx' := g.wire_mono hp hx
  rw [R.wire_split p i ha hb, AddSubgroup.mem_sup] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := hx'
  refine ⟨y, ?_⟩
  rw [add_sub_cancel_left]
  exact ⟨⟨_, fun _ h => by rw [update_of_ne h], hy⟩,
    ⟨_, by simp, hy⟩, ⟨_, by simp, hz⟩⟩

private theorem exists_below (x : g.Space) (i r) :
    ∃ y ∈ g.below i r, x - y ∈ g.above i r := by
  obtain ⟨_, _, rfl⟩ := g.exists_incl x
  obtain ⟨y, _, hy⟩ := R.exists_below_wide (g.incl_mem ..) i r
  exact ⟨y, hy⟩

private theorem eq_choice {x y : g.Space} (hy : y ∈ g.below i r)
    (hy' : x - y ∈ g.above i r) : (R.exists_below x i r).choose = y := by
  obtain ⟨hz, hz'⟩ := (R.exists_below x i r).choose_spec
  refine sub_eq_zero.mp (R.gap (sub_mem hz hy) ?_)
  simpa only [sub_sub_sub_cancel_left] using sub_mem hy' hz'

/-- Prefix projection on an axis. -/
def head (i : α) (r : ℝ) : g.Space →+ g.Space where
  toFun x := (R.exists_below x i r).choose
  map_zero' := R.eq_choice (zero_mem _) (sub_mem (zero_mem _) (zero_mem _))
  map_add' x y := by
    obtain ⟨hx, hx'⟩ := (R.exists_below x i r).choose_spec
    obtain ⟨hy, hy'⟩ := (R.exists_below y i r).choose_spec
    exact R.eq_choice (add_mem hx hy) (by rw [add_sub_add_comm]; exact add_mem hx' hy')

theorem head_below (i r x) : R.head i r x ∈ g.below i r :=
  (R.exists_below x i r).choose_spec.1

theorem sub_head_above (i r x) : x - R.head i r x ∈ g.above i r :=
  (R.exists_below x i r).choose_spec.2

theorem head_eq (hy : y ∈ g.below i r) (hy' : x - y ∈ g.above i r) : R.head i r x = y :=
  R.eq_choice hy hy'

theorem head_eq_self (hx : x ∈ g.below i r) : R.head i r x = x :=
  R.head_eq hx (by rw [sub_self]; exact zero_mem _)

theorem head_eq_zero (hx : x ∈ g.above i r) : R.head i r x = 0 :=
  R.head_eq (zero_mem _) (by rwa [sub_zero])

theorem head_wide (i r) (hx : x ∈ g.wire p) : R.head i r x ∈ g.wide i p := by
  obtain ⟨_, hw, hy, hy'⟩ := R.exists_below_wide hx i r
  rwa [R.head_eq hy hy']

theorem head_comm_of (F : g.Space →+ g.Space)
    (hb : ∀ ⦃z⦄, z ∈ g.below i r → F z ∈ g.below i r)
    (ha : ∀ ⦃z⦄, z ∈ g.above i r → F z ∈ g.above i r)
    (x) : R.head i r (F x) = F (R.head i r x) := by
  apply R.head_eq (hb (R.head_below ..))
  rw [← map_sub]
  exact ha (R.sub_head_above ..)

theorem head_comm_of_wire (F : g.Space →+ g.Space)
    (h : ∀ p z, z ∈ g.wire p → ∃ q, q i ≤ p i ∧ F z ∈ g.wire q)
    (r x) : R.head i r (F x) = F (R.head i r x) := by
  apply R.head_comm_of
  · rintro z ⟨p, hp, hz⟩
    obtain ⟨q, hq, hq'⟩ := h p z hz
    exact ⟨q, (cover_mono hq).1.trans hp, hq'⟩
  · rintro z ⟨p, hp, hz⟩
    obtain ⟨q, hq, hq'⟩ := h p z hz
    exact ⟨q, (cover_mono hq).2.trans hp, hq'⟩

/-- Difference of prefix projections (signed if `b < a`). -/
@[expose] def cell (i : α) (a b : ℝ) : g.Space →+ g.Space :=
  R.head i b - R.head i a

theorem cell_wide (i a b) (hx : x ∈ g.wire p) : R.cell i a b x ∈ g.wide i p :=
  sub_mem (R.head_wide _ _ hx) (R.head_wide _ _ hx)

theorem cell_comm_of_wire (F : g.Space →+ g.Space)
    (h : ∀ p z, z ∈ g.wire p → ∃ q, q i ≤ p i ∧ F z ∈ g.wire q)
    (a b x) : R.cell i a b (F x) = F (R.cell i a b x) := by
  simp [cell, R.head_comm_of_wire F h]

theorem cell_comm {j} (h : i ≠ j) (a b c d x) :
    R.cell i a b (R.cell j c d x) = R.cell j c d (R.cell i a b x) := by
  apply R.cell_comm_of_wire
  intro p z hz
  obtain ⟨q, hq, hq'⟩ := R.cell_wide j c d hz
  exact ⟨q, hq i h, hq'⟩

theorem cell_actor {t : g.Actor} {s} (ht : t.Shifts s) (hi : s i = 0)
    (a b x) : R.cell i a b (t x) = t (R.cell i a b x) :=
  R.cell_comm_of_wire t.act (fun p _ hz => ⟨_, by simp [hi], ht p hz⟩) a b x

theorem cell_support (hab : a ≤ b) (hx : x ∈ g.wire p) (hne : R.cell i a b x ≠ 0) :
    a < (cover (p i)).1 ∧ -(cover (p i)).2 < b := by
  constructor
  · by_contra! h
    have ha : x ∈ g.below i a := ⟨p, h, hx⟩
    exact hne (sub_eq_zero.mpr
      ((R.head_eq_self (below_mono hab ha)).trans (R.head_eq_self ha).symm))
  · by_contra! h
    have hb : x ∈ g.above i b := ⟨p, le_neg.mp h, hx⟩
    exact hne (sub_eq_zero.mpr
      ((R.head_eq_zero hb).trans (R.head_eq_zero (above_anti hab hb)).symm))

theorem cell_wire (hab : a ≤ b) (hx : x ∈ g.wire p)
    {q} (hi : box (b, -a) ≤ q i) (hq : ∀ j, j ≠ i → p j ≤ q j) :
    R.cell i a b x ∈ g.wire q := by
  have h : R.cell i a b x ∈ g.below i b :=
    sub_mem (R.head_below ..) (below_mono hab (R.head_below ..))
  have h' : R.cell i a b x ∈ g.above i a := by
    have := sub_mem (R.sub_head_above i a x) (above_anti hab (R.sub_head_above i b x))
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨v, hv, hv'⟩ := h'
  obtain ⟨w, hw, hw'⟩ := R.cell_wide i a b hx
  refine g.wire_mono ?_ (R.wire_inf hw' (R.wire_inf hu' hv'))
  intro j
  rcases eq_or_ne j i with rfl | hj
  · apply inf_le_right.trans
    exact le_trans ((cover_le ..).mp
      ⟨(cover_mono inf_le_left).1.trans hu, (cover_mono inf_le_right).2.trans hv⟩) hi
  · exact inf_le_left.trans ((hw j hj).trans (hq j hj))

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
