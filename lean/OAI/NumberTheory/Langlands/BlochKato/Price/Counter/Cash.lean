module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mat.Mill
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cyclic

/-!
# Ordinary tensor pre-room
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
open Sheet

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

local notation "O" => o k

namespace Cash

variable (k s) in
abbrev base : Base O k s where
  S _ := Mat.site O
  V := Sheet k s
  act := turn
  law := turn_mul
  commute := turn_commute
  u := cell 0
  t := cross

local notation "C" => base k s

lemma matrix (p : Finset s) (a : (C).Maps) :
    MatrixOf p a ((C).op p a) := by
  let : DecidableEq s := fun a b => Classical.propDecidable _
  induction p using Finset.induction_on with
  | empty =>
    rw [(C).op_empty]
    exact matrix_empty _
  | insert i p hi h =>
    rw [(C).op_insert' hi]
    exact h.insert hi

lemma on_iff (p : Set s) (x : Sheet k s) :
    (C).On p x ↔ ∀ m ∈ x.support, ∀ i ∉ p, m i = 0 := by
  constructor
  · intro h m hm i hi
    have e : turn i Mat.e x = x := h i hi
    have f : turn i Mat.e x m = x m := by rw [e]
    rw [turn_e] at f
    split at f
    · assumption
    exact False.elim ((Finsupp.mem_support_iff.mp hm) f.symm)
  · intro h i hi
    change turn i Mat.e x = x
    ext m
    rw [turn_e]
    by_cases hm : x m = 0
    · simp [hm]
    · rw [ite_eq_left (h m (Finsupp.mem_support_iff.mpr hm) i hi)]

lemma localize (x : Sheet k s) :
    ∃ p : Finset s, (C).On p x := by
  refine ⟨x.support.biUnion (·.support), (on_iff ..).mpr ?_⟩
  intro m hm i hi
  exact not_ne_iff.mp (fun h =>
    hi (Finset.mem_biUnion.mpr ⟨_, hm, Finsupp.mem_support_iff.mpr h⟩))

lemma support (i) (x : Sheet k s) : ∃ a, Mat.Obj a ∧ turn i a x = x := by
  refine ⟨_, Mat.obj_mask (x.support.image (· i)), ?_⟩
  ext m
  rw [turn_mask]
  by_cases hm : x m = 0
  · simp [hm]
  · rw [ite_eq_left (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hm))]
lemma germ (p : Finset s) (m : Mark s) (hm : Off p 0 m) :
    seed C p (fun i => Mat.piece (m i) 0) = cell m := by
  let a (i : s) : Mat O := Mat.piece (m i) 0
  change (C).op p a (cell 0) = (cell m : Sheet k s)
  apply Finsupp.ext
  intro n
  refine (matrix p a 0 n).trans ?_
  rw [cell_apply]
  by_cases h : m = n
  · subst n
    rw [ite_eq_left hm, ite_eq_left rfl]
    simp [legs, a, Mat.piece_cell, cell_self]
  rw [ite_eq_right h]
  split
  next g =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finsupp.ext h)
    have ip : i ∈ p := by
      by_contra e
      exact hi ((hm i e).symm.trans (g i e))
    apply Finset.prod_eq_zero ip
    simp [a, Mat.piece_cell, cell_apply, hi]
  rfl

theorem cyclic : CyclicAction C where
  localize := localize
  support := support
  eu i := show turn i Mat.e (cell 0 : Sheet k s) = cell 0 by
    rw [turn_cell, Mat.run_e]
    simp only [Finsupp.coe_zero, Pi.zero_apply, cell_self, one_smul]
    exact turn_same_cell _ _
  nat := turn_cross
  unit := (cross_cell 0 0).trans (congrArg cell (Finsupp.ext (fun _ => rfl)))
  span p x hx := by
    rw [← cells_sum x]
    apply Submodule.sum_mem
    intro m hm
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, germ p m
      (fun i hi => ((on_iff ..).mp hx m hm i hi).symm)⟩)

variable (k s) in
abbrev model : Pre O k s where
  toBase := base k s
  valid := cyclic.valid
  frame _ := Mat.frame O

lemma model_mark (m : Mark I) :
    (model k s).mark m = cell (m.subtypeDomain (· ∈ s)) := by
  let p := m.support.subtype (· ∈ s)
  have h : Off p 0 (m.subtypeDomain (· ∈ s)) := by
    intro i hi
    change 0 = m i
    have : (i : I) ∉ m.support := fun h => hi (Finset.mem_subtype.mpr h)
    exact (Finsupp.notMem_support_iff.mp this).symm
  exact germ (k := k) p (m.subtypeDomain (· ∈ s)) h

/-- Every coupon is an ordinary tensor in the mark basis. -/
lemma spans (x : (model k s).V) :
    x ∈ Submodule.span k {v | ∃ m : Mark I, m.On s ∧ (model k s).mark m = v} := by
  rw [← cells_sum x]
  apply Submodule.sum_mem
  intro m _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  let e := Function.Embedding.subtype (· ∈ s)
  refine ⟨Finsupp.embDomain e m, ?_, ?_⟩
  · intro i hi
    rw [Finsupp.support_embDomain] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  · rw [model_mark]
    congr 1
    ext j
    change Finsupp.embDomain e m (e j) = m j
    simp

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
