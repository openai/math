module

public import OAI.NumberTheory.Langlands.BlochKato.Script

/-!
# Script presentations by finite slot charts

In P9 a thermal script is valid if presented by a good finite chart.
In some applications the chart itself matters; and for plans, we use
pure relative and pure axis charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Script

open Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A : Lab finiteKit}

/-- A slot chart for a thermal script. -/
structure Chart (B : Surface G) (A : Lab finiteKit) where
  ι : Type
  [finite : Fintype ι]
  d : ι → B.D
  t : ι → Tone A

attribute [instance] Chart.finite

namespace Chart

variable (C : Chart B A)

def total := ∑ j, C.d j

def script := chart C.d C.t

abbrev Good : Prop := Script.Good C.d C.t

/-- Presentation of a valid script by this chart. -/
def Presents (s : Script B.D A) : Prop := C.Good ∧ C.script = s

/-- Only relative slots. -/
def Relative : Prop := ∀ j, B.rel (B.age (C.d j)) = C.d j

/-- Only slots on the given axis. -/
def Axial (i : Bool) : Prop := ∀ j, B.axis i (B.side i (C.d j)) = C.d j

/-- Separation by disjoint total slots. -/
def Apart (D : Chart B A) : Prop := C.total ⊓ D.total = 0

@[instance_reducible]
def plus (D : Chart B A) : Chart B A where
  ι := C.ι ⊕ D.ι
  d := Sum.elim C.d D.d
  t := Sum.elim C.t D.t

@[instance_reducible]
def relOnly : Chart B A := { C with d j := B.rel (B.age (C.d j)) }

@[instance_reducible]
def axisOnly (i : Bool) : Chart B A := { C with d j := B.axis i (B.side i (C.d j)) }

@[instance_reducible]
def nil : Chart B A where
  ι := Empty
  d := 0
  t := 0

@[instance_reducible]
def one (d : B.D) (t : Tone A) : Chart B A where
  ι := Unit
  d _ := d
  t _ := t

@[simp] lemma plus_d_inl (D) (j) : (C.plus D).d (.inl j) = C.d j := rfl
@[simp] lemma plus_d_inr (D) (j) : (C.plus D).d (.inr j) = D.d j := rfl
@[simp] lemma plus_t_inl (D) (j) : (C.plus D).t (.inl j) = C.t j := rfl
@[simp] lemma plus_t_inr (D) (j) : (C.plus D).t (.inr j) = D.t j := rfl

@[simp] lemma plus_script (D) : (C.plus D).script = C.script + D.script := by
  simp [script, chart, plus, Fintype.sum_sum_type]

@[simp] lemma plus_total (D) : (C.plus D).total = C.total + D.total := by
  simp [total, plus, Fintype.sum_sum_type]

lemma relOnly_relative : C.relOnly.Relative := by intro; simp [relOnly]

lemma axisOnly_axial (i) : (C.axisOnly i).Axial i := by intro; simp [axisOnly]

@[simp] lemma relOnly_script : C.relOnly.script = C.script.relOnly := by
  funext a b
  simp [script, Script.relOnly, chart, single, relOnly]

@[simp] lemma axisOnly_script (i) : (C.axisOnly i).script = C.script.axisOnly i := by
  funext a b
  simp [script, Script.axisOnly, chart, single, axisOnly]

@[simp] lemma relOnly_total : C.relOnly.total = B.rel (B.age C.total) := by
  simp [total, relOnly]

@[simp] lemma axisOnly_total (i) : (C.axisOnly i).total = B.axis i (B.side i C.total) := by
  simp [total, axisOnly]

lemma nil_good : (nil : Chart B A).Good :=
  ⟨fun j => j.elim, fun {j} => j.elim, fun j => j.elim⟩

@[simp] lemma nil_script : (nil : Chart B A).script = 0 := by simp [nil, script, chart]
@[simp] lemma nil_total : (nil : Chart B A).total = 0 := by simp [nil, total]

lemma nil_presents : (nil : Chart B A).Presents 0 := ⟨nil_good, nil_script⟩

lemma nil_relative : (nil : Chart B A).Relative := fun j => j.elim

lemma nil_axial (i) : (nil : Chart B A).Axial i := fun j => j.elim

@[simp] lemma one_script (d : B.D) (t : Tone A) : (one d t).script = single d t := by
  simp [one, script, chart]

@[simp] lemma one_total (d : B.D) (t : Tone A) : (one d t).total = d := by simp [one, total]

lemma one_presents {d} (hd : B.Slot d) {t : Tone A} (ht : t.Good) :
    (one d t).Presents (single d t) :=
  ⟨⟨fun _ => hd, fun _ _ h => (h (show Eq (α := Unit) _ _ from Subsingleton.elim ..)).elim, fun _ => ht⟩, one_script d t⟩

variable {C} {D : Chart B A} {i : Bool}

lemma Good.total_nonneg (hc : C.Good) : 0 ≤ C.total :=
  Finset.sum_nonneg fun j _ => (hc.slot j).nonneg

lemma Good.le_total (hc : C.Good) (j) : C.d j ≤ C.total :=
  Finset.single_le_sum (f := C.d) (fun i _ => (hc.slot i).nonneg) (Finset.mem_univ j)

lemma Presents.valid {s} (hc : C.Presents s) : s.Valid := hc.2 ▸ hc.1.valid

lemma Relative.eq (h : C.Relative) : C.relOnly = C := by
  cases C
  unfold relOnly
  congr
  exact funext h

lemma Axial.eq (h : C.Axial i) : C.axisOnly i = C := by
  cases C
  unfold axisOnly
  congr
  exact funext h

lemma Relative.script (h : C.Relative) : C.script.relOnly = C.script := by
  rw [← relOnly_script, h.eq]

lemma Axial.script (h : C.Axial i) : C.script.axisOnly i = C.script := by
  rw [← axisOnly_script, h.eq]

lemma Relative.total (h : C.Relative) : B.rel (B.age C.total) = C.total := by
  rw [← relOnly_total, h.eq]

lemma Axial.total (h : C.Axial i) : B.axis i (B.side i C.total) = C.total := by
  rw [← axisOnly_total, h.eq]

lemma Good.relOnly (hc : C.Good) : C.relOnly.Good := by
  refine ⟨fun j => ?_, ?_, hc.tone⟩
  · have hn := (hc.slot j).nonneg
    refine (hc.slot j).of_le (B.rel.nonneg (B.age.nonneg hn)) ?_
    change B.rel _ ≤ C.d _
    exact B.le_iff.mpr ⟨by simp, fun i => by simpa using (B.side i).nonneg hn⟩
  · intro j k h
    change B.rel _ ⊓ B.rel _ = _
    rw [← map_inf, ← map_inf, hc.sep h, map_zero, map_zero]

lemma Good.axisOnly (hc : C.Good) (i) : (C.axisOnly i).Good := by
  refine ⟨fun j => ?_, ?_, hc.tone⟩
  · have hn := (hc.slot j).nonneg
    refine (hc.slot j).of_le ((B.axis i).nonneg ((B.side i).nonneg hn)) ?_
    change B.axis i _ ≤ C.d _
    refine B.le_iff.mpr ⟨by simpa using B.age.nonneg hn, fun k => ?_⟩
    by_cases h : k = i
    · simp [h]
    · simpa [h] using (B.side k).nonneg hn
  · intro j k h
    change B.axis i _ ⊓ B.axis i _ = _
    rw [← map_inf, ← map_inf, hc.sep h, map_zero, map_zero]

lemma Presents.relOnly {s} (hc : C.Presents s) : C.relOnly.Presents s.relOnly :=
  ⟨hc.1.relOnly, by rw [relOnly_script, hc.2]⟩

lemma Presents.axisOnly {s} (hc : C.Presents s) (i) : (C.axisOnly i).Presents (s.axisOnly i) :=
  ⟨hc.1.axisOnly i, by rw [axisOnly_script, hc.2]⟩

lemma Apart.symm (h : C.Apart D) : D.Apart C := (inf_comm ..).trans h

lemma Good.plus (hc : C.Good) (hd : D.Good) (h : C.Apart D) : (C.plus D).Good := by
  have sep (j k) : C.d j ⊓ D.d k = 0 :=
    le_antisymm ((inf_le_inf (hc.le_total j) (hd.le_total k)).trans_eq h)
      (le_inf (hc.slot j).nonneg (hd.slot k).nonneg)
  refine ⟨?_, ?_, ?_⟩
  · rintro (j|k)
    · exact hc.slot j
    · exact hd.slot k
  · rintro (j|j) (k|k) hne
    · exact hc.sep (fun e => hne (congrArg Sum.inl e))
    · exact sep j k
    · exact (inf_comm ..).trans (sep k j)
    · exact hd.sep (fun e => hne (congrArg Sum.inr e))
  · rintro (j|k)
    · exact hc.tone j
    · exact hd.tone k

lemma Presents.plus {s t} (hc : C.Presents s) (hd : D.Presents t) (h : C.Apart D) :
    (C.plus D).Presents (s + t) :=
  ⟨hc.1.plus hd.1 h, by rw [plus_script, hc.2, hd.2]⟩

lemma Axial.apart (hc : C.Axial i) (gc : C.Good) (gd : D.Good)
    (z : B.side i D.total = 0) : C.Apart D := by
  refine le_antisymm ?_ (le_inf gc.total_nonneg gd.total_nonneg)
  rw [← hc.total]
  apply B.le_iff.mpr
  constructor
  · rw [map_inf, B.age_axis, map_zero]; exact inf_le_left
  intro j
  rw [map_inf, map_zero]
  by_cases h : j = i
  · rw [h, z]; exact inf_le_right
  · rw [B.side_axis_ne h]; exact inf_le_left

lemma Axial.apart_rel (hc : C.Axial i) (hd : D.Relative) (gc : C.Good) (gd : D.Good) :
    C.Apart D := hc.apart gc gd (by rw [← hd.total, B.side_rel])

end Chart

lemma Valid.exists_chart {s : Script B.D A} (hs : s.Valid) :
    ∃ C : Chart B A, C.Presents s := by
  obtain ⟨ι, f, d, t, h, e⟩ := hs; exact ⟨⟨ι, d, t⟩, h, e⟩

lemma Valid.relOnly {s : Script B.D A} (hs : s.Valid) : s.relOnly.Valid := by
  obtain ⟨_, h⟩ := hs.exists_chart; exact h.relOnly.valid

lemma Valid.axisOnly {s : Script B.D A} (hs : s.Valid) (i) : (s.axisOnly i).Valid := by
  obtain ⟨_, h⟩ := hs.exists_chart; exact (h.axisOnly i).valid

lemma Valid.exists_relative {s : Script B.D A} (hs : s.Valid) (e : s.relOnly = s) :
    ∃ C : Chart B A, C.Presents s ∧ C.Relative := by
  obtain ⟨_, h⟩ := hs.exists_chart
  rw [← e]
  exact ⟨_, h.relOnly, Chart.relOnly_relative _⟩

lemma Valid.exists_axial {s : Script B.D A} (hs : s.Valid) {i} (e : s.axisOnly i = s) :
    ∃ C : Chart B A, C.Presents s ∧ C.Axial i := by
  obtain ⟨_, h⟩ := hs.exists_chart
  rw [← e]
  exact ⟨_, h.axisOnly i, Chart.axisOnly_axial _ i⟩

end OAI.NumberTheory.Langlands.BlochKato.Script
