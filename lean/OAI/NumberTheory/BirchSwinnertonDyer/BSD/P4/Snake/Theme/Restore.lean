module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Restoring negative widths in the formal group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2

variable {s t : Finset ℝ} {x : ℝ}

namespace Theme

variable (T : Theme)

/-- The pole at negative width, before nominal rescaling on placements. -/
def dark : Pole := -(T.b • Pole.atBase .two)

/-- Positive width pole. -/
def light : Pole := T.b • Pole.H

/-- Restoring pins; `false`: archimedean, `true`: two. -/
def stop (p : Bool) : Pole :=
  T.b • Pole.atBase (if p then .two else .infinite ratInf)

lemma stop_nonneg (p) : 0 ≤ T.stop p := smul_nonneg T.good.b_pos.le (Pole.atBase_nonneg _)

lemma dark_add : T.dark + (T.stop false + T.stop true) = T.light :=
  by rw [← add_assoc]; exact neg_add_cancel_comm (T.stop true) _

/-- MV pins. -/
def pin (a : ℝ) (p : Bool) : Cut Form :=
  ⟨Twist.unary a (T.stop p), Twist.unary_nonneg a (T.stop_nonneg p)⟩

/-- Restore on a set of coordinates. -/
def raise (s : Finset ℝ) : Cut Form :=
  ∑ a ∈ s, (T.pin a false + T.pin a true)

/-- Restore all negative widths. -/
abbrev restore := T.raise T.A

lemma coe_pin (x p) : (T.pin x p : Form) = Twist.unary x (T.stop p) := rfl

lemma crop_pin (hx : x ∈ s) (p) : crop s (T.pin x p) = (T.pin x p : Form) :=
  crop_unary hx _

lemma crop_pin_zero (hx : x ∉ s) (p) : crop s (T.pin x p) = 0 :=
  crop_unary_zero hx _

@[simp] lemma raise_empty : T.raise ∅ = 0 := Finset.sum_empty

lemma raise_insert (h : x ∉ s) :
    T.raise (insert x s) = (T.pin x false + T.pin x true) + T.raise s :=
  Finset.sum_insert h

lemma raise_union (h : Disjoint s t) :
    T.raise (s ∪ t) = T.raise s + T.raise t :=
  Finset.sum_union h

lemma raise_mono (h : s ⊆ t) : T.raise s ≤ T.raise t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => (T.pin x false + T.pin x true).property

lemma raise_eq (s) : (T.raise s : Form) =
    ∑ x ∈ s, Twist.unary x (T.stop false + T.stop true) := by
  induction s using Finset.induction with
  | empty => rw [raise_empty, Finset.sum_empty]; rfl
  | insert _ _ hx ih =>
    rw [raise_insert T hx, Finset.sum_insert hx, ← ih, Twist.unary_add]; rfl

lemma raise_pole (s x) : (T.raise s : Form).pole x =
    if x ∈ s then T.stop false + T.stop true else 0 := by
  simp [raise_eq, Twist.pole_unary_apply,-Twist.unary_add]

lemma raise_seam (s) : (T.raise s : Form).seam = 0 := by simp [raise_eq]

lemma crop_raise (s t) : crop s (T.raise t) = (T.raise (s ∩ t) : Form) := by
  apply form_ext
  · simp [crop_pole,raise_pole,ite_and]
  · simp [crop_seam,raise_seam]

lemma crop_raise_same (h : t ⊆ s) :
    crop s (T.raise t) = (T.raise t : Form) := by
  rw [crop_raise, Finset.inter_eq_right.mpr h]

lemma crop_raise_zero (h : Disjoint s t) :
    crop s (T.raise t) = 0 := by
  rw [crop_raise, Finset.disjoint_iff_inter_eq_empty.mp h, raise_empty]; rfl

lemma dark_add_restore (h : x ∈ T.A) :
    T.dark + (T.restore : Form).pole x = T.light := by
  rw [raise_pole, _root_.ite_eq_left h, dark_add]

lemma restore_zero (h : x ∉ T.A) :
    (T.restore : Form).pole x = 0 := by rw [raise_pole, _root_.ite_eq_right h]

lemma disjoint : Disjoint T.posLists T.A :=
  Finset.disjoint_union_left.mpr ⟨T.trio.la.disjoint,T.trio.ab.disjoint.symm⟩

lemma restore_zero_pos (h : x ∈ T.posLists) :
    (T.restore : Form).pole x = 0 :=
  T.restore_zero (Finset.disjoint_left.mp T.disjoint h)

lemma crop_restore_l : crop T.L T.restore = 0 := T.crop_raise_zero T.trio.la.disjoint

lemma crop_restore_b : crop T.B T.restore = 0 := T.crop_raise_zero T.trio.ab.disjoint.symm

lemma crop_restore_a : crop T.A T.restore = (T.restore : Form) := T.crop_raise_same le_rfl

lemma crop_restore_ba : crop T.BA T.restore = (T.restore : Form) := T.crop_raise_same T.A_BA

lemma crop_restore_al : crop T.AL T.restore = (T.restore : Form) := T.crop_raise_same T.A_AL

lemma crop_restore_all : crop T.all T.restore = (T.restore : Form) := T.crop_raise_same T.A_all

lemma cropped_raise_add (s t v : Finset ℝ) (h : Disjoint s t) :
    crop s (T.raise v) + crop t (T.raise v) = crop (s ∪ t) (T.raise v) := by
  rw [crop_raise, crop_raise, crop_raise,
    Finset.union_inter_distrib_right, raise_union T
      (h.mono Finset.inter_subset_left Finset.inter_subset_left)]
  rfl

lemma cropped_raise_duet (d : Duet) (v : Finset ℝ) :
    crop (d.left.axes T) (T.raise v) + crop (d.right.axes T) (T.raise v) =
      crop (d.out.axes T) (T.raise v) := by
  rw [cropped_raise_add T _ _ _ (d.disjoint T), d.axes_out, Finset.union_comm]

end Theme
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
