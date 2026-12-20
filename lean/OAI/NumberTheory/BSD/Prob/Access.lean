module

public import OAI.NumberTheory.BSD.Prob.Stone
public import OAI.NumberTheory.BSD.Prob.Label
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Accessible events in a distributive context

An event is accessible when it agrees a.e. with a truth event. In a closed context,
accessibility is stable under countable union and intersection (but we don't in general
have complements). This is useful in empirical constructions: thresholds of a rate can
be accessed by monotone tests of its empirical estimators.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal symmDiff Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*}

lemma tendsto_finset_sup {L : Type*} [CompleteLattice L]
    [TopologicalSpace L] [SupConvergenceClass L] (u : ι → L) :
    Tendsto (fun s : Finset ι ↦ s.sup u) atTop (𝓝 (⨆ i, u i)) := by
  have e : (⨆ i, u i) = ⨆ s : Finset ι, s.sup u := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun s ↦ ?_)
    · exact le_iSup_of_le {i} (by simp)
    · exact Finset.sup_le fun i _ ↦ le_iSup u i
  rw [e]
  exact tendsto_atTop_iSup fun _ _ h ↦ Finset.sup_mono h

lemma tendsto_finset_inf {L : Type*} [CompleteLattice L]
    [TopologicalSpace L] [InfConvergenceClass L] (u : ι → L) :
    Tendsto (fun s : Finset ι ↦ s.inf u) atTop (𝓝 (⨅ i, u i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) u

namespace Stone

variable {L : Type*} [RankLat L] (D : Stone L)

/-- A cut represents an event if it holds on precisely that event, a.e. -/
def Represents (x : L) (s : Set D.Ω) : Prop := x ∈ D ∧ D.truth x =ᵐ[D.mass] s

def Accessible (s : Set D.Ω) : Prop := ∃ x, D.Represents x s

/-- The cut representing an event; junk value if inaccessible. -/
def cut (s : Set D.Ω) : L := open scoped Classical in
  if h : D.Accessible s then h.choose else ⊥

lemma represents_bot : D.Represents ⊥ ∅ :=
  ⟨D.bot_mem, by rw [D.truth_bot]⟩

lemma represents_top : D.Represents ⊤ univ :=
  ⟨D.top_mem, by rw [D.truth_top]⟩

lemma represents_truth {x : L} (hx : x ∈ D) : D.Represents x (D.truth x) :=
  ⟨hx, .rfl⟩

lemma accessible_truth (x : L) : D.Accessible (D.truth x) := by
  by_cases hx : x ∈ D
  · exact ⟨_, D.represents_truth hx⟩
  · rw [D.truth_of_notMem hx]
    exact ⟨_, D.represents_bot⟩

lemma accessible_empty : D.Accessible ∅ := ⟨_, D.represents_bot⟩
lemma accessible_univ : D.Accessible univ := ⟨_, D.represents_top⟩

variable {D} {x y : L} {s t : Set D.Ω}

lemma Accessible.represents (hs : D.Accessible s) : D.Represents (D.cut s) s := by
  rw [cut, dite_eq_left hs]; exact hs.choose_spec

namespace Represents

lemma accessible (h : D.Represents x s) : D.Accessible s := ⟨_, h⟩
lemma mem (h : D.Represents x s) : x ∈ D := h.1
lemma ae (h : D.Represents x s) : D.truth x =ᵐ[D.mass] s := h.2
lemma congr (h : D.Represents x s) (he : s =ᵐ[D.mass] t) : D.Represents x t :=
  ⟨h.mem, h.ae.trans he⟩

lemma nullMeasurableSet (h : D.Represents x s) : NullMeasurableSet s D.mass :=
  (D.truth_meas x).nullMeasurableSet.congr h.ae

lemma mass_eq (h : D.Represents x s) : D.mass s = ENNReal.ofReal (len x) := by
  rw [← measure_congr h.ae, D.mass_truth h.mem]

lemma len_eq (h : D.Represents x s) : len x = D.mass.real s := by
  rw [measureReal_def, h.mass_eq, ENNReal.toReal_ofReal (len_nonneg _)]

lemma sup (h : D.Represents x s) (h' : D.Represents y t) :
    D.Represents (x ⊔ y) (s ∪ t) := by
  refine ⟨D.sup_mem h.mem h'.mem, ?_⟩
  rw [D.truth_sup h.mem h'.mem]
  exact h.ae.union h'.ae

lemma inf (h : D.Represents x s) (h' : D.Represents y t) :
    D.Represents (x ⊓ y) (s ∩ t) := by
  refine ⟨D.inf_mem h.mem h'.mem, ?_⟩
  rw [D.truth_inf h.mem h'.mem]
  exact h.ae.inter h'.ae

lemma le_iff (h : D.Represents x s) (h' : D.Represents y t) :
    x ≤ y ↔ s ≤ᵐ[D.mass] t := by
  constructor
  · intro hxy
    exact h.ae.ge.trans ((show D.truth x ≤ᵐ[D.mass] D.truth y from
      ae_of_all _ (D.truth_mono h'.mem hxy)).trans h'.ae.le)
  · intro he
    have hst : (s ∩ t : Set _) =ᵐ[D.mass] s := by
      filter_upwards [he] with _ h using propext (and_iff_left_of_imp h)
    have hl : len (x ⊓ y) = len x := by
      rw [((h.inf h').congr hst).len_eq, h.len_eq]
    apply inf_eq_left.mp
    by_contra hne
    exact (strictMono_len (lt_of_le_of_ne inf_le_left hne)).ne hl

lemma mono (h : D.Represents x s) (h' : D.Represents y t) (hst : s ⊆ t) :
    x ≤ y := (h.le_iff h').mpr (ae_of_all _ hst)

lemma unique (h : D.Represents x s) (h' : D.Represents y s) :
    x = y := (h.mono h' Subset.rfl).antisymm (h'.mono h Subset.rfl)

lemma cut_eq (h : D.Represents x s) : D.cut s = x :=
  h.accessible.represents.unique h

lemma dist_eq (h : D.Represents x s) (h' : D.Represents y t) :
    dist x y = D.mass.real (s ∆ t) := by
  rw [dist_eq_d1, d1_eq_sub, (h.sup h').len_eq, (h.inf h').len_eq, symmDiff_eq_sup_sdiff_inf]
  change (D.mass (s ∪ t)).toReal - (D.mass (s ∩ t)).toReal =
    (D.mass ((s ∪ t) \ (s ∩ t))).toReal
  have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  rw [measure_sdiff' _ (h.inf h').nullMeasurableSet (measure_ne_top _ _),
    union_eq_left.mpr hsub, ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]

lemma iSup [Countable ι] {u : ι → L} {s : ι → Set D.Ω}
    (h : ∀ i, D.Represents (u i) (s i)) (hc : IsClosed (D : Set L)) :
    D.Represents (⨆ i, u i) (⋃ i, s i) := by
  classical
  have hf (f : Finset ι) : D.Represents (f.sup u) (⋃ i ∈ f, s i) := by
    induction f using Finset.induction_on with
    | empty => simpa using D.represents_bot
    | @insert i f _ ih => simpa using (h i).sup ih
  have ht := tendsto_finset_sup u
  have hm : (⨆ i, u i) ∈ D := hc.mem_of_tendsto ht (Eventually.of_forall fun f ↦ (hf f).mem)
  refine ⟨hm, (ae_eq_of_ae_subset_of_measure_ge ?_ ?_
    (NullMeasurableSet.iUnion fun i ↦ (h i).nullMeasurableSet) (measure_ne_top _ _)).symm⟩
  · filter_upwards [eventually_countable_forall.mpr fun i ↦
        ((h i).le_iff (D.represents_truth hm)).mp (le_iSup u i)] with w hw
    intro h'
    obtain ⟨i, hi⟩ := mem_iUnion.mp h'
    exact hw i hi
  · rw [D.mass_truth hm]
    apply le_of_tendsto (ENNReal.tendsto_ofReal ht.len) (Eventually.of_forall _)
    intro f
    rw [← (hf f).mass_eq]
    exact measure_mono (iUnion₂_subset fun i _ ↦ subset_iUnion s i)

lemma iInf [Countable ι] {u : ι → L} {s : ι → Set D.Ω}
    (h : ∀ i, D.Represents (u i) (s i)) (hc : IsClosed (D : Set L)) :
    D.Represents (⨅ i, u i) (⋂ i, s i) := by
  classical
  have hf (f : Finset ι) : D.Represents (f.inf u) (⋂ i ∈ f, s i) := by
    induction f using Finset.induction_on with
    | empty => simpa using D.represents_top
    | @insert i f _ ih => simpa using (h i).inf ih
  have ht := tendsto_finset_inf u
  have hm : (⨅ i, u i) ∈ D := hc.mem_of_tendsto ht (Eventually.of_forall fun f ↦ (hf f).mem)
  refine ⟨hm, ae_eq_of_ae_subset_of_measure_ge ?_ ?_
    (D.truth_meas _).nullMeasurableSet (measure_ne_top _ _)⟩
  · filter_upwards [eventually_countable_forall.mpr fun i ↦
        ((D.represents_truth hm).le_iff (h i)).mp (iInf_le u i)] with w hw
    intro h'
    exact mem_iInter.mpr fun i ↦ hw i h'
  · rw [D.mass_truth hm]
    apply ge_of_tendsto (ENNReal.tendsto_ofReal ht.len) (Eventually.of_forall _)
    intro f
    rw [← (hf f).mass_eq]
    exact measure_mono (subset_iInter₂ fun i _ ↦ iInter_subset s i)

end Represents

namespace Accessible

lemma congr (h : D.Accessible s) (he : s =ᵐ[D.mass] t) : D.Accessible t :=
  (h.represents.congr he).accessible

lemma union (hs : D.Accessible s) (ht : D.Accessible t) : D.Accessible (s ∪ t) :=
  (hs.represents.sup ht.represents).accessible

lemma inter (hs : D.Accessible s) (ht : D.Accessible t) : D.Accessible (s ∩ t) :=
  (hs.represents.inf ht.represents).accessible

lemma iUnion [Countable ι] {s : ι → Set D.Ω} (hs : ∀ i, D.Accessible (s i))
    (hc : IsClosed (D : Set L)) : D.Accessible (⋃ i, s i) :=
  (Represents.iSup (fun i ↦ (hs i).represents) hc).accessible

lemma iInter [Countable ι] {s : ι → Set D.Ω} (hs : ∀ i, D.Accessible (s i))
    (hc : IsClosed (D : Set L)) : D.Accessible (⋂ i, s i) :=
  (Represents.iInf (fun i ↦ (hs i).represents) hc).accessible

end Accessible

variable (D) {α : Type*} [MeasurableSpace α]

/-- Measurable observables accessible as labels. -/
structure Observable (f : D.Ω → α) : Prop where
  measurable : Measurable f
  accessible : ∀ ⦃s : Set α⦄, MeasurableSet s → D.Accessible (f ⁻¹' s)

variable {D} {f : D.Ω → α}

namespace Observable

variable (h : D.Observable f)

include h in
lemma rep {s : Set α} (hs : MeasurableSet s) :
    D.Represents (D.cut (f ⁻¹' s)) (f ⁻¹' s) := (h.accessible hs).represents

def label : Label L α where
  mass := D.mass.map f
  raw s hs := {
    yes := D.cut (f ⁻¹' s)
    no := D.cut (f ⁻¹' sᶜ)
    inf_eq_bot := ((h.rep hs).inf (h.rep hs.compl)).unique (by simpa using D.represents_bot)
    sup_eq_top := ((h.rep hs).sup (h.rep hs.compl)).unique (by simpa using D.represents_top) }
  len_raw {s} hs := by
    rw [Measure.map_apply h.measurable hs]
    exact (h.rep hs).mass_eq.symm
  raw_mono {s t hs ht} hst :=
    ⟨(h.rep hs).mono (h.rep ht) (preimage_mono hst),
      (h.rep ht.compl).mono (h.rep hs.compl) (preimage_mono (compl_subset_compl.mpr hst))⟩
  raw_univ := Cell.ext D.represents_top.cut_eq
    ((h.rep MeasurableSet.univ.compl).unique (by simpa using D.represents_bot))
  raw_compl {s} hs := Cell.ext rfl (congrArg (fun t ↦ D.cut (f ⁻¹' t)) (compl_compl _))

lemma label_mass : h.label.mass = D.mass.map f := rfl

lemma represents_ev {s : Set α} (hs : MeasurableSet s) :
    D.Represents (h.label.ev s) (f ⁻¹' s) := by
  change D.Represents (D.cut (f ⁻¹' toMeasurable h.label.mass s)) (f ⁻¹' s)
  exact (h.rep (measurableSet_toMeasurable h.label.mass s)).congr
    (ae_of_ae_map h.measurable.aemeasurable hs.nullMeasurableSet.toMeasurable_ae_eq)

lemma ev_mem (s : Set α) : h.label.ev s ∈ D :=
  (h.rep (measurableSet_toMeasurable h.label.mass s)).mem

end Observable
end Stone
end OAI.NumberTheory.BSD
