module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorSplit

/-!
# Combs

Fix coherent split gauges on scalar cells assembled from a plain rectangle
(the back of the comb) together with scalar teeth, one on each of a finite
set of additional axes. We assume validity, in particular goodness on
all trims, i.e. all subsets of the axes. The definition `draw` of the
gauged comb cell uses binary splitting in any fixed order. Then any
partition of the comb into two parts also yields a peel with precise
coordinate labels: this follows recursively by associativity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2

@[expose] section

@[ext] structure Comb (C : Context) where
  back : C.R.Rect
  tooth : ℝ → Option (Dress C)

end

namespace Comb
variable {C : Context} (a : Comb C) (s t : Set ℝ)

@[expose] section

def dom : Set ℝ := {i | a.tooth i ≠ none}

def axes : Set ℝ := a.back.live ∪ a.dom

def get (i : ℝ) : Dress C := (a.tooth i).getD C.bare

theorem get_of_notMem {i} (h : i ∉ a.dom) : a.get i = C.bare := by
  simp [get,not_ne_iff.mp h]

@[instance_reducible] def cell : TCell where
  w := 1
  ps := ∑ᶠ i ∈ a.dom, (a.get i).cell.ps
  d := LegTwist.rectangle a.back +
    ∑ᶠ i ∈ a.dom, ((a.get i).cell.d - LegTwist.base C.R.ref)

open Classical in
@[instance_reducible]
def trim : Comb C where
  back := a.back.trim s
  tooth i := if i ∈ s then a.tooth i else none

structure Valid : Prop where
  plain : C.Plain a.back
  finite : a.dom.Finite
  disjoint : Disjoint a.back.live a.dom
  valid : ∀ i ∈ a.dom, (a.get i).Valid
  scalar : ∀ i ∈ a.dom, (a.get i).cell.w = 1
  support : ∀ i ∈ a.dom, (a.get i).support = {i}
  good_trim : ∀ t, (a.trim t).cell.Good C (a.trim t).axes

end

@[simp] theorem trim_back : (a.trim s).back = a.back.trim s := rfl

@[simp] theorem trim_dom : (a.trim s).dom = a.dom ∩ s := by
  ext i; by_cases hi : i ∈ s <;> simp [dom,trim,hi]

@[simp] theorem trim_axes : (a.trim s).axes = a.axes ∩ s := by
  simp [axes,Set.union_inter_distrib_right]

@[simp] theorem trim_get {i} (hi : i ∈ s) : (a.trim s).get i = a.get i := by
  simp [get,trim,hi]

@[simp] theorem trim_univ : a.trim Set.univ = a :=
  Comb.ext (by simp) (by simp [trim])

@[simp] theorem trim_trim : (a.trim s).trim t = a.trim (s ∩ t) :=
  Comb.ext (by simp) (by
    funext i; by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [trim,hs,ht])

variable {a}

theorem Valid.good (h : a.Valid) : a.cell.Good C a.axes := by
  simpa only [trim_univ] using h.good_trim Set.univ

theorem Valid.trim (h : a.Valid) : (a.trim s).Valid := by
  refine ⟨h.plain.trim s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trim_dom]; exact h.finite.inter_of_left _
  · rw [trim_back, Box.live_trim, trim_dom]
    exact h.disjoint.mono Set.inter_subset_left Set.inter_subset_left
  · rw [trim_dom]
    intro i hi; rw [trim_get _ _ hi.2]; exact h.valid i hi.1
  · rw [trim_dom]
    intro i hi; rw [trim_get _ _ hi.2]; exact h.scalar i hi.1
  · rw [trim_dom]
    intro i hi; rw [trim_get _ _ hi.2]; exact h.support i hi.1
  · intro t; rw [trim_trim]; exact h.good_trim _

private theorem Valid.sum_trim {M : Type*} [AddCommMonoid M] (h : a.Valid) (f : Dress C → M) :
    ∑ᶠ i ∈ (a.trim s).dom, f ((a.trim s).get i) +
      ∑ᶠ i ∈ (a.trim sᶜ).dom, f ((a.trim sᶜ).get i) =
      ∑ᶠ i ∈ a.dom, f (a.get i) := by
  have eq (t) : ∑ᶠ i ∈ (a.trim t).dom, f ((a.trim t).get i) =
      ∑ᶠ i ∈ a.dom ∩ t, f (a.get i) :=
    finsum_mem_congr (trim_dom ..) fun i hi => by rw [trim_get _ _ hi.2]
  rw [eq, eq, ← finsum_mem_union, ← Set.inter_union_distrib_left, Set.union_compl_self,
    Set.inter_univ]
  · exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
  all_goals exact h.finite.inter_of_left _

theorem Valid.attach (h : a.Valid) :
    (a.trim s).cell.attach C.R.ref (a.trim sᶜ).cell = a.cell := by
  refine TCell.ext rfl (h.sum_trim s (fun x => x.cell.ps)) ?_
  have d := (Context.Plain.peel (h.plain.trim s) (h.plain.trim sᶜ) (a.back.glue_trim s)).d
  change LegTwist.rectangle a.back.pole =
    (LegTwist.rectangle (a.trim s).back).boxplus C.R.ref
      (LegTwist.rectangle (a.trim sᶜ).back) at d
  simp only [TCell.attach_d, cell]
  rw [d, ← h.sum_trim s (fun x => x.cell.d - LegTwist.base C.R.ref),
    LegTwist.boxplus_eq, LegTwist.boxplus_eq]
  abel

theorem cell_empty (e : a.dom = ∅) :
    (C.plain a.back).cell = a.cell :=
  TCell.ext rfl (by simp [cell,e]; rfl) (by simp [cell,e]; rfl)

variable {i : ℝ}

theorem Valid.trim_singleton_back (h : a.Valid) (hi : i ∈ a.dom) :
    (a.trim {i}).back = Box.base :=
  Box.trim_of_disjoint (h.disjoint.mono_right (Set.singleton_subset_iff.mpr hi))

theorem Valid.cell_singleton (h : a.Valid) (hi : i ∈ a.dom) :
    (a.trim {i}).cell = (a.get i).cell := by
  refine TCell.ext (h.scalar i hi).symm ?_ ?_
  all_goals simp [cell,hi,h.trim_singleton_back hi,-trim_back]
  change LegTwist.base C.R.ref + _ = _
  abel

theorem Valid.axes_finite (h : a.Valid) : a.axes.Finite := h.good.block.finite

theorem Valid.card_lt (h : a.Valid) (e : ¬ a.axes ⊆ s) :
    (a.trim s).axes.ncard < a.axes.ncard := by
  rw [trim_axes]
  exact Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hs =>
    e (hs.trans Set.inter_subset_right)⟩ h.axes_finite

theorem Valid.card_erase (h : a.Valid) (hi : i ∈ a.dom) :
    (a.trim {i}ᶜ).axes.ncard < a.axes.ncard :=
  h.card_lt _ (fun e => e (Or.inr hi) rfl)

open Classical in
private noncomputable def seed (a : Comb C) : Dress C :=
  if h : a.Valid ∧ a.dom.Nonempty then
    let b := a.trim {h.2.some}ᶜ
    (a.get h.2.some).join ((seed b).fit b.cell b.axes)
  else C.plain a.back
termination_by a.axes.ncard
decreasing_by exact h.1.card_erase h.2.some_mem

noncomputable def basis (a : Comb C) : Gauge (a.cell.raw C a.axes) :=
  ((seed a).fit a.cell a.axes).basis

/-- Dressed cell of the comb. -/
@[expose, instance_reducible]
def draw (a : Comb C) : Dress C :=
  ⟨a.cell,a.axes,a.basis⟩

@[simp] theorem draw_cell (a : Comb C) : a.draw.cell = a.cell := rfl
@[simp] theorem draw_support (a : Comb C) : a.draw.support = a.axes := rfl

theorem draw_empty (e : a.dom = ∅) : a.draw = C.plain a.back := by
  change Dress.fit _ _ (seed _) = _
  rw [seed, dite_eq_right (by simp [e])]
  exact Dress.fit_eq (cell_empty e) (by change a.back.live = _; simp [axes,e])

theorem Valid.exists_draw (h : a.Valid) (ha : a.dom.Nonempty) :
    ∃ i ∈ a.dom, a.draw = (a.get i).join (a.trim {i}ᶜ).draw := by
  let i := ha.some
  have hi : i ∈ a.dom := ha.some_mem
  refine ⟨i,hi,?_⟩
  change Dress.fit _ _ (seed _) = _
  rw [seed,dite_eq_left (And.intro h ha)]
  apply Dress.fit_eq (X := (a.get i).join (a.trim {i}ᶜ).draw)
  · rw [Dress.join_cell, draw_cell, ← h.cell_singleton hi]; exact h.attach _
  · rw [Dress.join_support, h.support i hi, draw_support, trim_axes]
    have : i ∈ a.axes := Or.inr hi
    ext j
    by_cases e : j = i <;> simp [e,this]

namespace Valid

private theorem split_aux (h : a.Valid) (hi : i ∈ a.dom)
    (e : a.draw = (a.get i).join (a.trim {i}ᶜ).draw) (v : (a.trim {i}ᶜ).draw.Valid) :
    Dress.Split (a.get i) (a.trim {i}ᶜ).draw a.draw := by
  have hg : a.draw.cell.Good C a.draw.support := h.good
  rw [e] at hg ⊢
  refine (h.valid i hi).split_join v ?_ rfl hg
  rw [h.support i hi, draw_support, trim_axes]
  exact disjoint_compl_right.mono_right Set.inter_subset_right

theorem draw_valid {a : Comb C} (h : a.Valid) : a.draw.Valid := by
  rcases Set.eq_empty_or_nonempty a.dom with hd | hd
  · rw [draw_empty hd]; exact h.plain.valid
  · obtain ⟨i,hi,e⟩ := h.exists_draw hd
    exact (h.split_aux hi e (draw_valid (h.trim _))).z
termination_by a.axes.ncard
decreasing_by exact h.card_erase hi

end Valid
variable {s t}

theorem trim_self (h : a.axes ⊆ s) : a.trim s = a :=
  Comb.ext (Box.trim_self (Set.subset_union_left.trans h)) (by
    funext i
    by_cases hi : i ∈ s
    · simp [trim, hi]
    · have : a.tooth i = none :=
        not_ne_iff.mp (fun e => hi (h (Or.inr e)))
      simp [trim,hi,this])

theorem draw_of_disjoint (h : Disjoint a.axes s) : (a.trim s).draw = C.bare := by
  rw [draw_empty (by
    rw [trim_dom]; exact (h.mono_left Set.subset_union_right).inter_eq),
    trim_back, Box.trim_of_disjoint (h.mono_left Set.subset_union_left)]

namespace Valid

theorem draw_single (h : a.Valid) (hi : i ∈ a.dom) :
    (a.trim {i}).draw = a.get i := by
  obtain ⟨j,hj,e⟩ := (h.trim {i}).exists_draw (by simp [hi])
  obtain rfl : j = i := by simpa [hi] using hj
  rw [e,trim_get _ _ (Set.mem_singleton _),draw_of_disjoint,Dress.join_bare]
  rw [trim_axes]
  exact disjoint_compl_right.mono_left Set.inter_subset_right

theorem exists_split (h : a.Valid) (ha : a.dom.Nonempty) :
    ∃ i ∈ a.dom, Dress.Split (a.trim {i}).draw (a.trim {i}ᶜ).draw a.draw := by
  obtain ⟨i,hi,e⟩ := h.exists_draw ha
  refine ⟨i,hi,?_⟩
  rw [h.draw_single hi]
  exact h.split_aux hi e (h.trim _).draw_valid

theorem peel (h : a.Valid) (s) :
    Dress.Peel (a.trim s).draw (a.trim sᶜ).draw a.draw :=
  ⟨(h.trim _).draw_valid, (h.trim _).draw_valid, h.draw_valid, by
    simp only [draw_support,trim_axes]
    exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right,
    rfl,(h.attach s).symm⟩

theorem split {a : Comb C} (h : a.Valid) (s) :
    Dress.Split (a.trim s).draw (a.trim sᶜ).draw a.draw := by
  rcases Set.eq_empty_or_nonempty a.dom with hd | hd
  · rw [draw_empty hd, draw_empty (by simp [hd]), draw_empty (by simp [hd])]
    exact (h.plain.trim _).split (h.plain.trim _) (a.back.glue_trim _)
  obtain ⟨i,hi,k⟩ := h.exists_split hd
  have key (t : Set ℝ) (ht : i ∈ t) :
      Dress.Split (a.trim t).draw (a.trim tᶜ).draw a.draw := by
    have lt : {i} ⊆ t := Set.singleton_subset_iff.mpr ht
    by_cases e : a.axes ⊆ t
    · rw [trim_self e, draw_of_disjoint (disjoint_compl_right.mono_left e)]
      exact h.draw_valid.split_bare
    have l := split (h.trim t) {i}
    have m := split (h.trim {i}ᶜ) t
    rw [trim_trim,trim_trim, Set.inter_eq_self_of_subset_right lt] at l
    rw [trim_trim,trim_trim, Set.inter_comm _ t,
      Set.inter_eq_self_of_subset_right (Set.compl_subset_compl.mpr lt)] at m
    refine Dress.Peel.split_left l m (h.peel t) k ?_
    simp only [draw_support,trim_axes]
    exact disjoint_compl_right.mono (Set.inter_subset_right.trans lt) Set.inter_subset_right
  by_cases hi : i ∈ s
  · exact key s hi
  · simpa only [compl_compl] using (key sᶜ hi).swap rfl
termination_by a.axes.ncard
decreasing_by
  · exact h.card_lt _ e
  · exact h.card_erase hi

end Valid
end Comb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
