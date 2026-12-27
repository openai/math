module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad

/-!
# Resolving a positive sweep by interval stars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


namespace Triad

variable {ι : Type} {J : Finset ι}

open scoped Classical

/-- Further corner reached by the kernel directions. -/
def endpt (t : Triad J) : Corner J :=
  ⟨t.s ∪ t.k, Finset.union_subset t.s_sub t.k_sub⟩

@[simp] lemma primal_endpt (s : Corner J) : (primal s).endpt = s :=
  Subtype.ext (Finset.union_empty s.val)

lemma base_le (t : Triad J) : t.base ≤ t.endpt := Finset.subset_union_left

lemma k_end (t : Triad J) : t.k ⊆ t.endpt.val := Finset.subset_union_right

lemma end_diff (t : Triad J) :
    (t.endpt.val : Set ι) \ t.base.val = t.k := by
  simp only [endpt, Finset.coe_union]
  ext i
  exact ⟨fun hi => hi.1.resolve_left hi.2,
    fun hi => ⟨Or.inr hi,Finset.disjoint_left.mp t.disjoint hi⟩⟩

end Triad

namespace Ribbon

variable {ι : Type} {J : Finset ι}

section

variable (X : Corners J → Ribbon) (f : ι → ℝ)

/-- Sweep paying for any activation from width reserve.
Includes all squeezing cubes. -/
structure Positive : Prop extends Sweep X f where
  gap : ∀ j ∈ J, f j ∉ (X (start J)).leaves →
    ((X (finish J)).star.spoke (f j)).mass < (X (finish J)).width (f j)

@[instance_reducible] def dart (t : Triad J) : Dart :=
  ⟨X t.base, X t.endpt, f '' t.k⟩

@[instance_reducible] def triData (C : Context) (t : Triad J) : TreeWireData :=
  (dart X f t).data C

@[simp] theorem dart_primal (s) : dart X f (Triad.primal s) = .one (X s) := by
  simp [dart,Dart.one]

@[simp] theorem triData_primal (C s) :
    triData X f C (Triad.primal s) = (X s).wireData C := by
  rw [triData,dart_primal,Dart.data_one]

end

variable {C : Context} {X : Corners J → Ribbon} {f : ι → ℝ}

theorem Squeeze.positive (h : Squeeze X f) : Positive X f where
  toSweep := h.toSweep
  gap j hj h' := (h' (h.active j hj)).elim

namespace Sweep

variable (h : Sweep X f)
include h

theorem trim_end (t : Triad J) : (X t.base).Trim (X t.endpt) (f '' t.k) :=
  t.end_diff ▸ h.trim t.base t.endpt t.base_le

theorem offset (t : Triad J) (i : ℝ) (hi : i ∈ f '' (t.k : Set ι)) :
    (dart X f t).offset i = (X (finish J)).star.spoke i := by
  rw [Dart.offset_mem _ hi]
  obtain ⟨j,hj,rfl⟩ := hi
  exact h.spoke_on (t.k_end hj)

theorem offset_eq {s t : Triad J} (i : ℝ)
    (e : i ∈ f '' (s.k : Set ι) ↔ i ∈ f '' (t.k : Set ι)) :
    (dart X f s).offset i = (dart X f t).offset i := by
  by_cases hi : i ∈ f '' (s.k : Set ι)
  · rw [h.offset _ _ hi,h.offset _ _ (e.mp hi)]
  rw [Dart.offset_notMem _ hi,Dart.offset_notMem _ (mt e.mpr hi)]

theorem rel {s t : Triad J} (hst : s ≤ t) : (dart X f s).Rel (dart X f t) := by
  have tr := h.trim s.base t.base (Triad.base_mono hst)
  refine ⟨tr.root,tr.coeff,tr.base,tr.subset,tr.spoke_le,?_⟩
  intro i
  by_cases hi : i ∈ f '' (t.k : Set ι)
  · obtain ⟨j,hj,rfl⟩ := hi
    rw [h.offset _ _ ⟨j,hj,rfl⟩,h.offset _ _ ⟨j,hst.1 hj,rfl⟩]
  rw [Dart.offset_notMem _ hi]; exact fun _ => P3.Stars.Window.zero_le _

theorem line [DecidableEq ι] {j} {a b c} (l : Triad.Line j a b c) :
    Dart.Line (f j) (dart X f a) (dart X f b) (dart X f c) where
  big := congrArg X (Subtype.ext l.s)
  trim := h.step (s := b.base) (t := c.base) l.notMem_s l.right
  left := (h.offset _ _ ⟨_,l.mem_left,rfl⟩).trans (h.spoke_on (s := c.base) l.mem_right).symm
  off i hi := h.offset_eq i (by simp [l.left, hi])
  none := by
    apply Dart.offset_notMem
    rintro ⟨k,hk,hkj⟩
    have := h.inj (b.k_sub hk) l.mem hkj
    exact l.notMem_k (this ▸ hk)
  right := funext fun i => h.offset_eq i (by rw [l.k])

/-- Any extra leaf of a kernel vertex is a direction of activation. -/
theorem extra {t : Triad J} {i} (hi : i ∈ (dart X f t).extra) :
    i ∈ f '' (t.k : Set ι) ∧ i ∉ (X (start J)).leaves ∧
      i ∈ ((dart X f t).Y.leaves) ∧
      i ∈ (X (finish J)).leaves ∧
      (X t.endpt).star.spoke i = (X (finish J)).star.spoke i := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
  have hc := (((h.trim_end t).mem i).mp ha).resolve_left hb
  refine ⟨hc, fun e => hb ((h.fromStart t.base).subset e), ha, (h.toFinish _).subset ha, ?_⟩
  exact (Dart.offset_mem _ hc).symm.trans (h.offset _ _ hc)

end Sweep

theorem Positive.valid (h : Positive X f) (v : ∀ s, (X s).Valid C) (t : Triad J) :
    (dart X f t).Valid C := by
  refine ⟨v _,v _,h.trim_end t,?_⟩
  intro i hi
  obtain ⟨⟨j,hj,rfl⟩,hji,_,_,e⟩ := h.extra hi
  change ((X t.endpt).star.spoke _).mass < (X t.endpt).width _
  rw [e,h.width _ (finish J)]
  exact h.gap _ (t.k_sub hj) hji

/-- Reserve beyond ribbon ceilings for sections in the positive resolution. -/
def activation (X : Corners J → Ribbon) : ℝ :=
  let Y := X (finish J)
  ∑ i ∈ Y.leaves \ (X (start J)).leaves, (Y.star.spoke i).bonus (Y.width i)

lemma activation_nonneg (X : Corners J → Ribbon) : 0 ≤ activation X :=
  Finset.sum_nonneg (fun _ _ => Spoke.bonus_nonneg ..)

lemma activation_le (X : Corners J → Ribbon) :
    activation X ≤ (X (finish J)).bonus :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Spoke.bonus_nonneg ..)

theorem Squeeze.activation (h : Squeeze X f) : activation X = 0 := by
  have hs : (X (finish J)).leaves ⊆ (X (start J)).leaves := by
    intro i hi
    rcases ((h.fromStart (finish J)).mem i).mp hi with a | ⟨j,hj,rfl⟩
    · exact a
    · exact h.active _ hj
  simp [Ribbon.activation,Finset.sdiff_eq_empty_iff_subset.mpr hs]

namespace Sweep

variable (h : Sweep X f)
include h

lemma surcharge_le (t : Triad J) :
    (dart X f t).surcharge ≤ activation X := by
  have hs : (dart X f t).extra ⊆ (X (finish J)).leaves \ (X (start J)).leaves := by
    intro i hi
    obtain ⟨_,ha,_,hb,_⟩ := h.extra hi
    exact Finset.mem_sdiff.mpr ⟨hb,ha⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Spoke.bonus_nonneg ..))
  refine Finset.sum_le_sum fun i hi => le_of_eq ?_
  change ((X t.endpt).star.spoke _).bonus ((X t.endpt).width _) = _
  obtain ⟨_,_,_,_,e⟩ := h.extra hi
  rw [e,h.width _ (finish J)]

lemma ceil_le (t : Triad J) {b : ℝ} (hb : ∀ s, (X s).ceil C + activation X ≤ b) :
    (triData X f C t).ceil ≤ b := by
  change max ((X t.base).ceil C) ((X t.endpt).ceil C) + _ ≤ _
  rw [← max_add_add_right]
  exact max_le
    ((add_le_add le_rfl (h.surcharge_le t)).trans (hb _))
    ((add_le_add le_rfl (h.surcharge_le t)).trans (hb _))

end Sweep

end Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
