module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cube


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


open P2 SharedCat
open scoped Classical

/-- The shape of an interval star. -/
@[ext] structure Dart where
  X : Ribbon
  Y : Ribbon
  keys : Set ℝ

namespace Dart

/-- Original ribbon (no kernels). -/
abbrev one (X : Ribbon) : Dart := ⟨X, X, ∅⟩

variable (d : Dart)

/-- Leaves where a new spoke is activated. -/
def extra : Finset ℝ := d.Y.leaves \ d.X.leaves

/-- Width reserve for these leaf axes. -/
def surcharge : ℝ :=
  ∑ i ∈ d.extra, (d.Y.star.spoke i).bonus (d.Y.width i)

structure Valid (C : Context) : Prop where
  X : d.X.Valid C
  Y : d.Y.Valid C
  trim : d.X.Trim d.Y d.keys
  gap : ∀ i ∈ d.extra, (d.Y.star.spoke i).mass < d.Y.width i

def offset (i : ℝ) : Spoke := if i ∈ d.keys then d.Y.star.spoke i else 0

def back (i : ℝ) : TT ℝ := LegTwist.pair i d.X.star.root (d.offset i).seam

def cut (i : ℝ) : Cut (TT ℝ) :=
  if h : d.back i ≤ (d.X.cut i).val then Cut.ofLE h else 0

def twist : TT ℝ := d.X.twist - ∑ i ∈ d.Y.leaves, d.back i

@[instance_reducible]
def cell : TCell where
  w := d.X.word
  ps := d.X.leaves.val.map d.cut
  d := d.twist

@[instance_reducible]
def data (C : Context) : TreeWireData where
  cell := d.cell
  support := d.Y.axes C
  root := d.X.star.root
  ceil := max (d.X.ceil C) (d.Y.ceil C) + d.surcharge
  floor := min (d.X.floor C) (d.Y.floor C) - d.surcharge

variable {C : Context}

lemma surcharge_nonneg : 0 ≤ d.surcharge :=
  Finset.sum_nonneg (fun _ _ => Spoke.bonus_nonneg ..)

lemma surcharge_le : d.surcharge ≤ d.Y.bonus :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Spoke.bonus_nonneg ..)

lemma surcharge_eq_zero (h : d.Y.leaves ⊆ d.X.leaves) : d.surcharge = 0 := by
  simp [surcharge, extra, Finset.sdiff_eq_empty_iff_subset.mpr h]

variable {i : ℝ}

lemma offset_mem (hi : i ∈ d.keys) : d.offset i = d.Y.star.spoke i := ite_eq_left hi
lemma offset_notMem (hi : i ∉ d.keys) : d.offset i = 0 := ite_eq_right hi

lemma back_nonneg (i : ℝ) : 0 ≤ d.back i := map_nonneg _ (Spoke.seam_nonneg _)

lemma back_notMem (hi : i ∉ d.keys) : d.back i = 0 := by simp [back, d.offset_notMem hi]

lemma cut_notMem (hi : i ∉ d.keys) : d.cut i = d.X.cut i := by
  have h : d.back i ≤ (d.X.cut i).val := (d.back_notMem hi).le.trans (d.X.cut i).property
  unfold cut; rw [dite_eq_left h]
  apply Subtype.ext
  simp [d.back_notMem hi]

section
variable (X : Ribbon)

@[simp] lemma extra_one : (one X).extra = ∅ := by simp [extra]
@[simp] lemma surcharge_one : (one X).surcharge = 0 := (one X).surcharge_eq_zero le_rfl

lemma valid_one (h : X.Valid C) : (one X).Valid C :=
  ⟨h,h,.refl _,by rw [extra_one]; simp⟩

lemma offset_one (i : ℝ) : (one X).offset i = 0 := (one X).offset_notMem not_false
lemma cut_one : (one X).cut = X.cut := funext fun _ => (one X).cut_notMem not_false

lemma twist_one : (one X).twist = X.twist := by simp [twist,back,offset]
lemma cell_one : (one X).cell = X.cell :=
  TCell.ext rfl (show X.leaves.val.map _ = X.leaves.val.map _ from congrArg (Multiset.map · X.leaves.val) (cut_one X)) (twist_one X)

lemma data_one (C) : (one X).data C = X.wireData C := by
  unfold data Ribbon.wireData
  rw [cell_one, surcharge_one]; simp
end

namespace Valid

variable {d}

lemma keys (h : d.Valid C) (hi : i ∈ d.keys) : i ∈ d.Y.leaves := h.trim.leaf hi
lemma extra (h : d.Valid C) (hi : i ∈ d.extra) : i ∈ d.keys :=
  ((h.trim.mem i).mp (Finset.mem_sdiff.mp hi).1).resolve_left (Finset.mem_sdiff.mp hi).2

lemma offset (h : d.Valid C) (i : ℝ) : (d.offset i).Valid := by
  by_cases hi : i ∈ d.keys
  · exact d.offset_mem hi ▸ h.Y.spoke (h.keys hi)
  · exact d.offset_notMem hi ▸ Spoke.valid_zero

lemma offset_le (h : d.Valid C) (hi : i ∈ d.X.leaves) :
    d.offset i ≤ d.X.star.spoke i := by
  by_cases hk : i ∈ d.keys
  · rw [d.offset_mem hk]; exact h.trim.spoke_le i hi
  · rw [d.offset_notMem hk]; exact fun _ => P3.Stars.Window.zero_le _

lemma seam_le (h : d.Valid C) (hi : i ∈ d.X.leaves) :
    (d.offset i).seam ≤ (d.X.star.spoke i).seam :=
  ((h.offset i).profile_le (h.X.spoke hi)).mpr (h.offset_le hi)

lemma back_le (h : d.Valid C) (hi : i ∈ d.X.leaves) : d.back i ≤ (d.X.cut i).val :=
  OrderHomClass.monotone (LegTwist.pair ..) (h.seam_le hi)

lemma back_mem (h : d.Valid C) (hi : i ∈ d.keys) : d.back i = (d.Y.cut i).val := by
  simp [back,d.offset_mem hi,h.trim.root]

lemma coe_cut (h : d.Valid C) (hi : i ∈ d.X.leaves) :
    (d.cut i).val = (d.X.cut i).val - d.back i := by
  unfold cut; rw [dite_eq_left (h.back_le hi)]; rfl

end Valid

end Dart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
