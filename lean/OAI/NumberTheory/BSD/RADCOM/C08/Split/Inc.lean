module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Slot
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Group

/-!
# Inclusions for a weave

`Slot.inc g h` where g : w.Good and h : s ⊆ t.
Also `Slot.byFactor S a ha ai` slot represented by a : X*S ≅ Y.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Slot

open Sheet Ob Arr
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Rectangle]

section
variable {X Y Z S T : C.Ob}

/-- Slot represented by a spectator and an isomorphism. -/
def byFactor (S : C.Ob) (a : C.Arr) (ha : a :ₒ X * S ⟶ Y) (ai : a.Iso) : Slot X Y :=
  (ofIso a ha ai).comp (right X S)

theorem byFactor_one (a : C.Arr) (ha : a :ₒ X * 1 ⟶ Y) (ai : a.Iso) :
    byFactor 1 a ha ai = ofIso a (by wt) ai := by
  rw [byFactor, right_one, ofIso_comp_eq]

/-- Changing spectator. -/
theorem byFactor_change {a b : C.Arr}
    (ha : a :ₒ X * S ⟶ Y) (ai : a.Iso) (hb : b :ₒ T ⟶ S) (bi : b.Iso) :
    byFactor S a ha ai = byFactor T (a ⊚ X.id * b) (by wt) (by wt) := by
  rw [byFactor, byFactor, ← comp_ofIso a ha ai _ ((show X.id :ₒ X ⟶ X by wt).mul hb) (by wt),
    comp_assoc, right_iso (show X.id :ₒ X ⟶ X by wt) hb (by wt) bi]
  rw [show ofIso X.id .. = ofEq rfl from rfl, comp_ofEq_refl]

theorem byFactor_comp {a b : C.Arr}
    (ha : a :ₒ X * S ⟶ Y) (ai : a.Iso) (hb : b :ₒ Y * T ⟶ Z) (bi : b.Iso) :
    (byFactor T b hb bi).comp (byFactor S a ha ai) =
      byFactor (S * T) (b ⊚ a * T.id) (by wt) (by wt) := by
  unfold byFactor
  rw [comp_assoc, ← comp_assoc (right ..),
    ← right_iso ha (show T.id :ₒ T ⟶ T by wt) ai (by wt), comp_assoc, ← comp_assoc,
    comp_ofIso, ← right_assoc, ← comp_assoc _ (ofEq _), ofIso_comp_eq]

theorem byFactor_congr {a b : C.Arr} {ha : a :ₒ X * S ⟶ Y} {ai : a.Iso}
    {hb : b :ₒ X * T ⟶ Y} {bi : b.Iso} (e : S = T) (f : a = b) :
    byFactor S a ha ai = byFactor T b hb bi := by cases e; cases f; rfl

end

variable {ι : Type*} {s t u : Finset ι} {w : C.Weave ι} (g : w.Good)

/-- Inclusion slot for nested finsets. -/
def inc (h : s ⊆ t) : Slot (w.obj s) (w.obj t) :=
  byFactor (w.obj (t \ s)) (w.mul s (t \ s))
    (by simpa only [Finset.union_sdiff_of_subset h] using g.mul_on s (t \ s))
    (g.mul_iso Finset.disjoint_sdiff)

theorem inc_eq [inst : DecidableEq ι] (h : s ⊆ t) (d : Disjoint s u) (e : s ∪ u = t) :
    inc g h = byFactor (w.obj u) (w.mul s u)
      (by rw [← e]; exact g.mul_on s u) (g.mul_iso d) := by
  have : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst inst
  unfold inc
  have eqn (a : Finset ι) (ha : ∀ i, i ∈ a ↔ i ∈ t ∧ i ∉ s) : a = u := by
    subst t
    ext i
    rw [ha, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun k =>
      Finset.disjoint_left.mp d k h⟩⟩
  apply byFactor_congr
  · exact congrArg w.obj (eqn _ fun _ => Finset.mem_sdiff)
  · exact congrArg (w.mul s) (eqn _ fun _ => Finset.mem_sdiff)

theorem inc_union [DecidableEq ι] (d : Disjoint s t) :
    inc g (s := s) (t := s ∪ t) Finset.subset_union_left =
      (ofIso _ (g.mul_on s t) (g.mul_iso d)).comp (right _ _) :=
  inc_eq g _ d rfl

theorem inc_union_right [DecidableEq ι] (d : Disjoint s t) :
    inc g (s := t) (t := s ∪ t) Finset.subset_union_right =
      (ofIso _ (g.mul_on s t) (g.mul_iso d)).comp (left _ _) := by
  rw [inc_eq g _ d.symm (Finset.union_comm ..), left, ← comp_assoc, swap, comp_ofIso]
  exact byFactor_congr rfl (g.comm d.symm).symm

theorem inc_refl :
    inc g (s := s) (t := s) (by rfl) = ofEq rfl := by
  rw [inc_eq g _ (Finset.disjoint_empty_right _) (Finset.union_empty _),
    byFactor_change _ _ g.unit_on g.unit_iso]
  trans byFactor 1 (w.obj s).id (by wt) (by wt)
  · exact byFactor_congr rfl (g.mul_unit s)
  · rw [byFactor_one]; rfl

private theorem triple (dst : Disjoint s t) (du : Disjoint (s ∪ t) u) :
    (inc g (s := s ∪ t) (t := s ∪ t ∪ u) Finset.subset_union_left).comp
      (inc g (s := s) Finset.subset_union_left) =
      inc g (Finset.subset_union_left.trans Finset.subset_union_left) := by
  obtain ⟨dsu, dtu⟩ := Finset.disjoint_union_left.mp du
  rw [inc_eq g _ du rfl, inc_eq g _ dst rfl, byFactor_comp,
    inc_eq g _ (Finset.disjoint_union_right.mpr ⟨dst, dsu⟩) (Finset.union_assoc ..).symm]
  symm
  rw [byFactor_change _ _ (g.mul_on t u) (g.mul_iso dtu)]
  exact byFactor_congr rfl (g.assoc dst dsu dtu).symm

theorem inc_trans (h : s ⊆ t) (k : t ⊆ u) :
    (inc g k).comp (inc g h) = inc g (h.trans k) := by
  have dec {v w : Finset ι} (h : v ⊆ w) : ∃ z, Disjoint v z ∧ v ∪ z = w :=
    ⟨w \ v, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩
  obtain ⟨_, d, rfl⟩ := dec h
  obtain ⟨_, d', rfl⟩ := dec k
  exact triple g d d'


end OAI.NumberTheory.BSD.RADCOM.Split.Slot
