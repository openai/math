module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Box
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Wall

/-!
# Pigments on boxes
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


/-- Increment windows on a poset. Incomparable increments must
have separated supports on the same leaf. -/
structure Pigment (α : Type) [PartialOrder α] where
  dash : ℕ → α → Win
  apart {x y : α} (nxy : ¬ x ≤ y) (nyx : ¬ y ≤ x) (i : ℕ) :
    ∃ ε > 0, ∀ u v, 0 < dash i x u → 0 < dash i y v → ε ≤ dist u v

namespace Pigment

variable {I : Finset ℕ} {i r : ℕ} {α : Type} [PartialOrder α]
  (g : Pigment α) {x y : α}

def total (i : ℕ) (s : Finset α) : Win := ∑ x ∈ s, g.dash i x

lemma total_mono (i : ℕ) : Monotone (g.total i) := by
  intro s t h u
  simp only [total, Win.sum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => (g.dash i x).nonneg u)

@[simp] lemma total_empty (i) : g.total i ∅ = 0 := by simp [total]

lemma exists_pos (i : ℕ) {s : Finset α} {u : ℝ} (h : 0 < g.total i s u) :
    ∃ x ∈ s, 0 < g.dash i x u := by
  rw [total,Win.sum_apply] at h
  by_contra! n
  exact h.not_ge (Finset.sum_nonpos n)

open scoped Classical

lemma total_inter (s t : Finset α)
    (hs : ∀ ⦃x y⦄, x ≤ y → y ∈ s → x ∈ s)
    (ht : ∀ ⦃x y⦄, x ≤ y → y ∈ t → x ∈ t)
    (u : ℝ) :
    min (g.total i s u) (g.total i t u) ≤ g.total i (s ∩ t) u := by
  by_contra! f
  rw [lt_min_iff] at f
  have aux {a : Finset α} (ha : s ∩ t ⊆ a)
      (h : g.total i (s ∩ t) u < g.total i a u) :
      ∃ x ∈ a, x ∉ s ∩ t ∧ 0 < g.dash i x u := by
    by_contra! n
    simp only [total,Win.sum_apply] at h
    exact h.ne (Finset.sum_subset ha (fun x hx hx' =>
      (n x hx hx').antisymm ((g.dash i x).nonneg _)))
  obtain ⟨x,hx,nx,px⟩ := aux Finset.inter_subset_left f.1
  obtain ⟨y,hy,ny,py⟩ := aux Finset.inter_subset_right f.2
  have a : ¬ x ≤ y := fun e => nx (Finset.mem_inter.mpr ⟨hx,ht e hy⟩)
  have b : ¬ y ≤ x := fun e => ny (Finset.mem_inter.mpr ⟨hs e hx,hy⟩)
  obtain ⟨ε,hep,gap⟩ := g.apart a b i
  exact hep.not_ge ((gap _ _ px py).trans_eq (dist_self _))

lemma total_erase {s : Finset α} (hx : x ∈ s) :
    g.total i (s.erase x) + g.dash i x = g.total i s :=
  Finset.sum_erase_add _ _ hx

lemma split {s : Finset α} (hx : x ∈ s) (hy : y ∈ s)
    (nxy : ¬ x ≤ y) (nyx : ¬ y ≤ x) :
    Win.Split (g.total i s) (g.total i (s.erase x)) (g.total i (s.erase y))
      (g.total i ((s.erase x).erase y)) := by
  obtain ⟨ε,hep,gap⟩ := g.apart nxy nyx i
  have ne : y ≠ x := fun e => nyx e.le
  have ex (u) : g.total i (s.erase x) u + g.dash i x u = g.total i s u := by
    rw [← Win.add_apply,total_erase _ hx]
  have ey (u) : g.total i (s.erase y) u + g.dash i y u = g.total i s u := by
    rw [← Win.add_apply,total_erase _ hy]
  have z (u) : g.dash i x u = 0 ∨ g.dash i y u = 0 := by
    rcases ((g.dash i x).nonneg u).eq_or_lt with h|h
    · exact .inl h.symm
    rcases ((g.dash i y).nonneg u).eq_or_lt with k|k
    · exact .inr k.symm
    exact (hep.not_ge ((gap _ _ h k).trans_eq (dist_self _))).elim
  constructor
  · intro u
    rcases z u with h|h
    · rw [max_eq_left] <;> linarith [ex u,ey u,(g.dash i y).nonneg u]
    · rw [max_eq_right] <;> linarith [ex u,ey u,(g.dash i x).nonneg u]
  · intro u
    have yy : g.total i ((s.erase x).erase y) u + g.dash i y u = g.total i (s.erase x) u := by
      rw [← Win.add_apply,total_erase _ (Finset.mem_erase.mpr ⟨ne,hy⟩)]
    rcases z u with h|h
    · rw [min_eq_right] <;> linarith [ex u,ey u,(g.dash i y).nonneg u]
    · rw [min_eq_left] <;> linarith [ex u,ey u,(g.dash i x).nonneg u]
  · refine ⟨ε,hep,fun u v hu hv => gap u v ?_ ?_⟩
    · linarith [ex u,ey u,(g.dash i y).nonneg u]
    · linarith [ex v,ey v,(g.dash i x).nonneg v]

variable [LocallyFiniteOrderBot α] [Inhabited α]
  {s t : Box I α} {p q : Vec I α}

/-- Principal window. -/
def spot (i : ℕ) (x : α) := g.total i (Finset.Iic x)

/-- Drop the last increment of a principal window. -/
def fade (i : ℕ) (x : α) := g.total i ((Finset.Iic x).erase x)

omit [Inhabited α] in
lemma spot_mono (i) : Monotone (g.spot i) := fun _ _ h =>
  g.total_mono _ (fun _ hz => Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hz).trans h))

omit [Inhabited α] in
lemma fade_le (i x) : g.fade i x ≤ g.spot i x :=
  g.total_mono _ (Finset.erase_subset ..)

omit [Inhabited α] in
lemma fade_add (i x) : g.fade i x + g.dash i x = g.spot i x :=
  g.total_erase (Finset.mem_Iic.mpr le_rfl)

/-- Tuple of principal windows. -/
def stamp (p : Vec I α) : Windows := fun i => g.spot i (p i)

/-- Tuple of window sums. Use the default principal window off the
index set, so equality at rectangles is global. -/
def ink (s : Box I α) : Windows :=
  fun i => if i ∈ I then g.total i (s i) else g.spot i default

lemma ink_on (hi : i ∈ I) : g.ink s i = g.total i (s i) := ite_eq_left hi

lemma ink_empty (hi : i ∈ I) (he : s i = ∅) : g.ink s i = 0 := by
  rw [g.ink_on hi,he,total_empty]

lemma ink_rect : g.ink (Box.rect p) = g.stamp p := by
  funext i
  unfold ink stamp
  split
  · rename_i hi
    rw [Box.rect_apply _ hi]; rfl
  · rename_i hi
    rw [p.outside hi]

lemma ink_mono (h : s ≤ t) (i : ℕ) : g.ink s i ≤ g.ink t i := by
  unfold ink
  split
  · exact g.total_mono _ (Box.sub h i)
  · exact le_rfl

lemma cut_ne {j} (e : j ≠ i) : g.ink (s.cut i x) j = g.ink s j := by
  unfold ink
  rw [Box.cut_ne s e]

lemma cut_erase (hi : i ∈ I) :
    g.ink (s.cut i x) i = g.total i ((s i).erase x) := by
  rw [g.ink_on hi, Box.cut, Vec.set_self _ hi]

lemma cut_update (hi : i ∈ I) :
    g.ink (s.cut i x) = Function.update (g.ink s) i (g.total i ((s i).erase x)) := by
  funext j
  rcases eq_or_ne j i with rfl|e
  · rw [Function.update_self,g.cut_erase hi]
  · rw [Function.update_of_ne e,g.cut_ne e]

lemma ink_pred (hi : i ∈ I) :
    g.ink (Box.pred p i) = Function.update (g.stamp p) i (g.fade i (p i)) := by
  unfold Box.pred
  rw [g.cut_update hi,ink_rect, Box.rect_apply _ hi]; rfl

/-- Fade selected leaves, others zero (choice off leaves immaterial). -/
def paper (p : Vec I α) (F : Set ℕ) : Windows :=
  fun i => if i ∈ F then g.fade i (p i) else 0

variable {F : Set ℕ}

lemma paper_mem (hi : i ∈ F) : g.paper p F i = g.fade i (p i) := ite_eq_left hi
lemma paper_not (hi : i ∉ F) : g.paper p F i = 0 := ite_eq_right hi

lemma paper_le (p : Vec I α) (F) (i) : g.paper p F i ≤ g.stamp p i := by
  unfold paper
  split
  · exact g.fade_le _ _
  · exact Win.zero_le _

lemma pred_taper (hi : i ∈ I) (hf : i ∈ F) :
    g.ink (Box.pred p i) = taper (g.stamp p) (g.paper p F) i := by
  rw [ink_pred _ hi, taper, paper_mem _ hf]

variable {s : Box (I.erase r) α} {hr : r ∈ I}

/-- Binary union at area level. -/
lemma cut_area (hi : i ∈ I.erase r) (hx : x ∈ s i) (hy : y ∈ s i)
    (nxy : ¬ x ≤ y) (nyx : ¬ y ≤ x) :
    (fan hr (g.ink (s.cut i x))).area ⊔ (fan hr (g.ink (s.cut i y))).area =
      (fan hr (g.ink s)).area := by
  let c : (fan hr (g.ink s)).Cut :=
    ⟨i,hi, g.total i ((s i).erase x), g.total i ((s i).erase y),
      g.total i (((s i).erase x).erase y), by
        change Win.Split (g.ink s i) _ _ _
        rw [g.ink_on hi]
        exact g.split hx hy nxy nyx⟩
  rw [g.cut_update hi,g.cut_update hi]
  exact c.sup

end Pigment

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
