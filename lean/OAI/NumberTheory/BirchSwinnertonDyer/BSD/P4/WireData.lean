module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Box

/-!
# Putting a ribbon on the wire

These are the data for the section and band cells. In particular the cell `cell`
before changing the root twist always uses the full physical base `twist`. We keep one
cut per leaf (including a zero cut if the window is empty).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open SharedCat P2

namespace Spoke

/-- Cut for a spoke from leaf `i` to root `j`. -/
def cut (i j : ℝ) (w : Spoke) : Cut (TT ℝ) :=
  LegTwist.edgeCut i j ⟨w.seam, w.seam_nonneg⟩

variable (i j : ℝ) (w : Spoke)

@[simp] lemma coe_cut :
    (w.cut i j).val = LegTwist.pair i j w.seam := rfl

lemma Valid.cut_mono {w w' : Spoke} (h : w.Valid) (h' : w'.Valid)
    (e : w ≤ w') : w.cut i j ≤ w'.cut i j :=
  show (LegTwist.pair i j w.seam : TT ℝ) ≤ LegTwist.pair i j w'.seam from
    OrderHomClass.monotone (LegTwist.pair i j) (show w.seam ≤ w'.seam from (h.profile_le h').mpr e)

@[simp] lemma cut_zero : cut i j 0 = 0 :=
  Subtype.ext (by simp)

lemma live_cut : (w.cut i j).val.live 0 ⊆ {i,j} := by
  simp [LegTwist.live, Twist.live]
  exact Twist.support_pair ..

end Spoke


namespace Ribbon

variable (r : Ribbon)

/-- Spoke cut. Used for `i ∈ r.leaves`. -/
def cut (i : ℝ) : Cut (TT ℝ) :=
  (r.star.spoke i).cut i r.star.root

/-- Cuts of the root wire. -/
def cuts : Multiset (Cut (TT ℝ)) :=
  r.leaves.val.map r.cut

/-- The physical rectangular twist. -/
def twist : TT ℝ :=
  LegTwist.rectangle r.base

/-- Root cell, before band markings and pole shifts. -/
@[instance_reducible]
def cell : TCell where
  w := r.word
  ps := r.cuts
  d := r.twist

variable (C : Context)

/-- The ribbon as wire data. -/
@[instance_reducible]
def wireData : TreeWireData where
  cell := r.cell
  support := r.axes C
  root := r.star.root
  ceil := r.ceil C
  floor := r.floor C

@[simp] lemma coe_cut (i : ℝ) :
    (r.cut i).val = LegTwist.pair i r.star.root (r.star.spoke i).seam := rfl

lemma mem_cuts {p} : p ∈ r.cuts ↔ ∃ i ∈ r.leaves, r.cut i = p := Multiset.mem_map

lemma cut_mem {i} (hi : i ∈ r.leaves) : r.cut i ∈ r.cuts :=
  r.mem_cuts.mpr ⟨_, hi, rfl⟩

@[simp] lemma card_cuts : r.cuts.card = r.leaves.card := Multiset.card_map ..

@[simp] lemma cell_w : r.cell.w = r.word := rfl
@[simp] lemma cell_ps : r.cell.ps = r.cuts := rfl
@[simp] lemma cell_d : r.cell.d = r.twist := rfl


@[simp] lemma wireData_cell : (r.wireData C).cell = r.cell := rfl
@[simp] lemma wireData_support : (r.wireData C).support = r.axes C := rfl
@[simp] lemma wireData_root : (r.wireData C).root = r.star.root := rfl
@[simp] lemma wireData_ceil : (r.wireData C).ceil = r.ceil C := rfl
@[simp] lemma wireData_floor : (r.wireData C).floor = r.floor C := rfl

lemma live_cut {i} (hi : i ∈ r.leaves) :
    (r.cut i).val.live 0 ⊆ r.star.face :=
  (Spoke.live_cut ..).trans <| Set.insert_subset_iff.mpr
    ⟨(r.mem_leaves.mp hi).1, Set.singleton_subset_iff.mpr r.star.root_mem⟩

lemma live_twist_eq (d : Pole) : r.twist.live d = {i | r.base i ≠ d} := by
  ext i
  simp [LegTwist.live, twist]
  rw [← not_iff_not]
  simp [Twist.notMem_live]

lemma live_twist (d : Pole) : r.twist.live d ⊆ r.live d :=
  r.live_twist_eq d ▸ fun _ => Or.inr

lemma fits_cell (d : Pole) : r.cell.Fits d (r.live d) := by
  refine ⟨r.axes_word.trans (Set.singleton_subset_iff.mpr (r.root_live d)), ?_,
    r.live_twist d⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := r.mem_cuts.mp hp
  exact (r.live_cut hi).trans (r.face_live d)


@[simp] lemma twist_le_twist {s : Ribbon} : r.twist ≤ s.twist ↔ r.base ≤ s.base :=
  LegTwist.rectangle_le_rectangle ..

@[simp] lemma twist_twist :
    r.twist.twist = Twist.rectangle r.base := rfl
@[simp] lemma leg_twist : r.twist.leg = 0 := rfl

@[simp] lemma cut_keep (s) : (r.keep s).cut = r.cut := rfl
@[simp] lemma twist_keep (s) : (r.keep s).twist = r.twist := rfl

lemma cuts_keep_mono {s t : Set ℝ} (h : s ⊆ t) :
    (r.keep s).cuts ≤ (r.keep t).cuts := by
  have : (r.keep s).leaves ⊆ (r.keep t).leaves := by
    simp [Finset.subset_iff]; exact fun i hi his => ⟨hi,h his⟩
  exact Multiset.map_le_map (Finset.val_le_iff.mpr this)

lemma cuts_keep_le (s) : (r.keep s).cuts ≤ r.cuts := by
  simpa using r.cuts_keep_mono (Set.subset_univ s)

@[simp] lemma cuts_keep_empty : (r.keep ∅).cuts = 0 := by
  simp [←Multiset.card_eq_zero, Finset.card_eq_zero, Finset.ext_iff]

lemma cons_cut_keep {s : Set ℝ} {i} (hi : i ∈ r.leaves) (hi' : i ∉ s) :
    r.cut i ::ₘ (r.keep s).cuts = (r.keep (insert i s)).cuts := by
  have hin : i ∉ (r.keep s).leaves := by simp [hi']
  have e : Finset.cons i _ hin = (r.keep (insert i s)).leaves := by
    ext j; simp
    by_cases j = i <;> simp_all
  unfold cuts
  rw [←e, Finset.cons_val, Multiset.map_cons]
  rfl


lemma cons_cut_omitLeaf {i} (hi : i ∈ r.leaves) :
    r.cut i ::ₘ (r.omitLeaf i).cuts = r.cuts := by
  have e : insert i {x | x ≠ i} = Set.univ := by ext; simp [Classical.em]
  simpa only [e, keep_univ] using r.cons_cut_keep hi (show i ∉ {x | x ≠ i} by simp)

lemma cell_omitLeaf {i} (hi : i ∈ r.leaves) :
    (r.omitLeaf i).cell.cut (r.cut i) = r.cell :=
  TCell.ext rfl (r.cons_cut_omitLeaf hi) rfl

lemma cuts_congr {r s : Ribbon} (hl : r.leaves = s.leaves)
    (hc : ∀ i ∈ r.leaves, r.cut i = s.cut i) : r.cuts = s.cuts :=
  Multiset.map_congr (congrArg Finset.val hl) (hl ▸ hc)

lemma cuts_of_star {r s : Ribbon} (h : r.star = s.star) : r.cuts = s.cuts := by
  simp [cuts, leaves, cut, h]

@[simp] lemma cuts_reset (v b) : (r.reset v b).cuts = r.cuts := rfl

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
