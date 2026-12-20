module

public import OAI.NumberTheory.BSD.Prob.Label.Cell
public import OAI.NumberTheory.BSD.Prob.Label.Ops
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Label events

The values on measurable sets form a Boolean σ-algebra. Extension
to arbitrary subsets by measurable hull preserves countable unions
and a.e. monotonicity. Intersection is preserved if either set is
(null-)measurable.

Convention: unprimed lemmas usually have `MeasurableSet` assumptions
or none; primes for `NullMeasurableSet`. Events can always be reduced to
measurable ones by `ev_toMeasurable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

namespace Label

variable (x : Label L α) {s t : Set α}

lemma ofReal_len_ev (s : Set α) : ENNReal.ofReal (len (x.ev s)) = x.mass s := by
  rw [ev, cell, x.len_raw, measure_toMeasurable]

lemma len_ev (s : Set α) : len (x.ev s) = x.mass.real s := by
  rw [Measure.real, ← x.ofReal_len_ev, ENNReal.toReal_ofReal (len_nonneg _)]

lemma yes_cell (s : Set α) : (x.cell s).yes = x.ev s := rfl

lemma raw_eq (hs : MeasurableSet s) : x.raw s hs = x.cell s := by
  refine Cell.eq_of_le_of_len (x.raw_mono (subset_toMeasurable ..)) ?_
  rw [x.yes_cell, x.len_ev, Measure.real, ← x.len_raw hs, ENNReal.toReal_ofReal (len_nonneg _)]

@[simp] lemma cell_toMeasurable (s : Set α) : x.cell (toMeasurable x.mass s) = x.cell s :=
  (x.raw_eq (measurableSet_toMeasurable ..)).symm

@[simp] lemma ev_toMeasurable (s : Set α) : x.ev (toMeasurable x.mass s) = x.ev s :=
  congrArg Cell.yes (x.cell_toMeasurable s)

lemma cell_mono_ae (h : s ≤ᵐ[x.mass] t) : x.cell s ≤ x.cell t := by
  let U := toMeasurable x.mass s ∪ toMeasurable x.mass t
  have hU : MeasurableSet U :=
    (measurableSet_toMeasurable ..).union (measurableSet_toMeasurable ..)
  have hm : x.mass U ≤ x.mass t := by
    rw [show U = _ from rfl, measure_toMeasurable_union, measure_union_toMeasurable]
    exact measure_mono_ae (h.mono fun _ hi => Or.rec hi id)
  have he : x.cell t = x.raw U hU := by
    refine Cell.eq_of_le_of_len (x.raw_mono subset_union_right) ?_
    rw [x.raw_eq, x.yes_cell, x.yes_cell, x.len_ev, x.len_ev]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [he]
  exact x.raw_mono subset_union_left

lemma ev_mono_ae (h : s ≤ᵐ[x.mass] t) : x.ev s ≤ x.ev t := (x.cell_mono_ae h).1

lemma cell_congr (h : s =ᵐ[x.mass] t) : x.cell s = x.cell t :=
  le_antisymm (x.cell_mono_ae h.le) (x.cell_mono_ae h.ge)

lemma ev_congr (h : s =ᵐ[x.mass] t) : x.ev s = x.ev t :=
  congrArg Cell.yes (x.cell_congr h)

@[gcongr] lemma cell_mono (h : s ⊆ t) : x.cell s ≤ x.cell t := x.cell_mono_ae h.eventuallyLE
@[gcongr] lemma ev_mono (h : s ⊆ t) : x.ev s ≤ x.ev t := (x.cell_mono h).1

@[simp] lemma cell_univ : x.cell univ = ⊤ := by rw [← x.raw_eq .univ, x.raw_univ]
@[simp] lemma ev_univ : x.ev univ = ⊤ := by rw [ev, cell_univ]; rfl

lemma cell_compl (hs : MeasurableSet s) : x.cell sᶜ = (x.cell s)ᶜ := by
  rw [← x.raw_eq hs.compl, ← x.raw_eq hs, x.raw_compl]

lemma cell_compl' (hs : NullMeasurableSet s x.mass) : x.cell sᶜ = (x.cell s)ᶜ := by
  rw [← x.cell_congr hs.toMeasurable_ae_eq.compl,
    x.cell_compl (measurableSet_toMeasurable ..), cell_toMeasurable]

lemma no_cell (hs : MeasurableSet s) : (x.cell s).no = x.ev sᶜ := by
  rw [ev, x.cell_compl hs]; rfl

lemma no_cell' (hs : NullMeasurableSet s x.mass) : (x.cell s).no = x.ev sᶜ := by
  rw [ev, x.cell_compl' hs]; rfl

@[simp] lemma cell_empty : x.cell ∅ = ⊥ := by simpa using x.cell_compl .univ
@[simp] lemma ev_empty : x.ev ∅ = ⊥ := by rw [ev, cell_empty]; rfl

lemma ev_eq_bot : x.ev s = ⊥ ↔ x.mass s = 0 := by
  rw [← x.ofReal_len_ev, ENNReal.ofReal_eq_zero, (len_nonneg _).ge_iff_eq', len_eq_zero]

lemma cell_eq_bot : x.cell s = ⊥ ↔ x.mass s = 0 :=
  Cell.yes_eq_bot.symm.trans x.ev_eq_bot

private lemma ev_sdiff_le (ht : NullMeasurableSet t x.mass) :
    x.ev (s \ t) ≤ (x.cell t).no := by
  rw [x.no_cell' ht]
  exact x.ev_mono inter_subset_right

lemma ev_split (s : Set α) (ht : NullMeasurableSet t x.mass) :
    x.ev (s ∩ t) ⊔ x.ev (s \ t) = x.ev s := by
  refine eq_of_len_eq (sup_le (x.ev_mono inter_subset_left) (x.ev_mono inter_subset_left)) ?_
  rw [Cell.len_sup (p := x.cell t) (x.ev_mono inter_subset_right) (x.ev_sdiff_le ht),
    x.len_ev, x.len_ev, x.len_ev]
  simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_inter_add_sdiff₀ s ht]

lemma ev_inter' (ht : NullMeasurableSet t x.mass) :
    x.ev (s ∩ t) = x.ev s ⊓ x.ev t :=
  (Cell.sup_inf_yes (p := x.cell t) (x.ev_mono inter_subset_right)
    (x.ev_sdiff_le ht)).symm.trans (congrArg (· ⊓ x.ev t) (x.ev_split s ht))

lemma ev_inter (ht : MeasurableSet t) : x.ev (s ∩ t) = x.ev s ⊓ x.ev t :=
  x.ev_inter' ht.nullMeasurableSet

lemma ev_inter_left' (hs : NullMeasurableSet s x.mass) :
    x.ev (s ∩ t) = x.ev s ⊓ x.ev t := by rw [inter_comm, x.ev_inter' hs, inf_comm]

lemma ev_inter_left (hs : MeasurableSet s) : x.ev (s ∩ t) = x.ev s ⊓ x.ev t :=
  x.ev_inter_left' hs.nullMeasurableSet

lemma cell_preserves (s t : Set α) : (x.cell s).Preserves (x.ev t) := by
  rw [← x.cell_toMeasurable s]
  have hs : NullMeasurableSet (toMeasurable x.mass s) x.mass :=
    (measurableSet_toMeasurable ..).nullMeasurableSet
  rw [← x.ev_split t hs]
  exact Cell.preserves_sup (x.ev_mono inter_subset_right) (x.ev_sdiff_le hs)

@[simp] lemma cell_comm (s t : Set α) : (x.cell s).Comm (x.cell t) := by
  refine ⟨x.cell_preserves s t, ?_⟩
  rw [← x.cell_toMeasurable t, x.no_cell (measurableSet_toMeasurable ..)]
  exact x.cell_preserves ..

lemma cell_inter' (ht : NullMeasurableSet t x.mass) :
    x.cell (s ∩ t) = (x.cell s).meet (x.cell t) := by
  refine Cell.eq_of_le_of_len ((x.cell_comm ..).le_meet.mpr
    ⟨x.cell_mono inter_subset_left, x.cell_mono inter_subset_right⟩) ?_
  rw [(x.cell_comm ..).yes_meet, yes_cell, yes_cell, yes_cell, x.ev_inter' ht]

lemma cell_inter (ht : MeasurableSet t) : x.cell (s ∩ t) = (x.cell s).meet (x.cell t) :=
  x.cell_inter' ht.nullMeasurableSet

lemma ev_union (s t : Set α) : x.ev (s ∪ t) = x.ev s ⊔ x.ev t := by
  apply le_antisymm _ (sup_le (x.ev_mono subset_union_left) (x.ev_mono subset_union_right))
  rw [← x.ev_toMeasurable t]
  let T := toMeasurable x.mass t
  rw [← x.ev_split (s ∪ t)
    (show NullMeasurableSet T x.mass from (measurableSet_toMeasurable ..).nullMeasurableSet)]
  refine sup_le ((x.ev_mono inter_subset_right).trans le_sup_right)
    (le_trans (x.ev_mono ?_) le_sup_left)
  intro a h
  exact h.1.resolve_right (fun ht => h.2 (subset_toMeasurable _ _ ht))

lemma cell_union (s t : Set α) : x.cell (s ∪ t) = (x.cell s).join (x.cell t) := by
  symm
  refine Cell.eq_of_le_of_len ((x.cell_comm ..).join_le.mpr
    ⟨x.cell_mono subset_union_left, x.cell_mono subset_union_right⟩) ?_
  rw [(x.cell_comm ..).yes_join, yes_cell, yes_cell, yes_cell, x.ev_union]

lemma gap_ev' (ht : NullMeasurableSet t x.mass) :
    gap (x.ev s) (x.ev t) = x.mass.real (s \ t) := by
  rw [← yes_cell, ← yes_cell, (x.cell_comm ..).gap_eq, x.no_cell' ht,
    yes_cell, ← x.ev_inter' ht.compl, len_ev]
  rfl

lemma gap_ev (ht : MeasurableSet t) : gap (x.ev s) (x.ev t) = x.mass.real (s \ t) :=
  x.gap_ev' ht.nullMeasurableSet

lemma ev_le_iff' (ht : NullMeasurableSet t x.mass) :
    x.ev s ≤ x.ev t ↔ s ≤ᵐ[x.mass] t := by
  rw [← gap_eq_zero, x.gap_ev' ht, ae_le_set, Measure.real,
    ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]

lemma ev_le_iff (ht : MeasurableSet t) : x.ev s ≤ x.ev t ↔ s ≤ᵐ[x.mass] t :=
  x.ev_le_iff' ht.nullMeasurableSet

lemma ev_eq_iff' (hs : NullMeasurableSet s x.mass) (ht : NullMeasurableSet t x.mass) :
    x.ev s = x.ev t ↔ s =ᵐ[x.mass] t := by
  rw [le_antisymm_iff, x.ev_le_iff' ht, x.ev_le_iff' hs]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.ge⟩⟩

lemma ev_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    x.ev s = x.ev t ↔ s =ᵐ[x.mass] t :=
  x.ev_eq_iff' hs.nullMeasurableSet ht.nullMeasurableSet

lemma ev_eq_top' (hs : NullMeasurableSet s x.mass) :
    x.ev s = ⊤ ↔ ∀ᵐ a ∂x.mass, a ∈ s := by
  rw [← x.ev_univ]
  exact (x.ev_eq_iff' hs MeasurableSet.univ.nullMeasurableSet).trans ae_eq_univ

lemma ev_eq_top (hs : MeasurableSet s) : x.ev s = ⊤ ↔ ∀ᵐ a ∂x.mass, a ∈ s :=
  x.ev_eq_top' hs.nullMeasurableSet

lemma dist_cell (s t : Set α) :
    dist (x.cell s) (x.cell t) = dist (x.ev s) (x.ev t) :=
  (x.cell_comm ..).dist_eq

open scoped symmDiff

lemma dist_ev' (hs : NullMeasurableSet s x.mass) (ht : NullMeasurableSet t x.mass) :
    dist (x.ev s) (x.ev t) = x.mass.real (s ∆ t) := by
  rw [dist_eq_d1, d1_eq, x.gap_ev' ht, x.gap_ev' hs]
  exact (measureReal_union₀ (ht.diff hs) disjoint_sdiff_sdiff.aedisjoint).symm

lemma dist_ev (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (x.ev s) (x.ev t) = x.mass.real (s ∆ t) :=
  x.dist_ev' hs.nullMeasurableSet ht.nullMeasurableSet

lemma dist_ev_le (s t : Set α) :
    dist (x.ev s) (x.ev t) ≤ x.mass.real (s ∆ t) := by
  rw [dist_eq_d1, d1_eq]
  have e (a b : Set α) : gap (x.ev a) (x.ev b) = x.mass.real (a \ toMeasurable x.mass b) := by
    rw [← x.ev_toMeasurable b, x.gap_ev (measurableSet_toMeasurable ..)]
  rw [e, e, ← measureReal_inter_add_sdiff (s := s ∆ t)
    (measurableSet_toMeasurable x.mass s)]
  apply add_le_add
  · exact measureReal_mono fun _ h => ⟨Or.inl ⟨h.1, fun k =>
      h.2 (subset_toMeasurable _ _ k)⟩, subset_toMeasurable _ _ h.1⟩
  · exact measureReal_mono fun _ h => ⟨Or.inr ⟨h.1, fun k =>
      h.2 (subset_toMeasurable _ _ k)⟩, h.2⟩

section
variable {ι : Type*}

lemma tendsto_cell {s : Set α} {t : ι → Set α} {l : Filter ι}
    (h : Tendsto (fun i => x.mass (t i ∆ s)) l (𝓝 0)) :
    Tendsto (fun i => x.cell (t i)) l (𝓝 (x.cell s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_cell]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => x.dist_ev_le (t i) s) ?_
  simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h

lemma tendsto_cell_iUnion [Preorder ι] [(atTop (α := ι)).IsCountablyGenerated]
    {s : ι → Set α} (hs : Monotone s) :
    Tendsto (fun i => x.cell (s i)) atTop (𝓝 (x.cell (⋃ i, s i))) := by
  let S := ⋃ i, s i
  have h i : dist (x.cell (s i)) (x.cell S) = x.mass.real S - x.mass.real (s i) := by
    rw [dist_cell, dist_rank_of_le (x.ev_mono (subset_iUnion s i)), len_ev, len_ev]
  rw [tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun i => dist (x.cell (s i)) (x.cell S)) _ _
  simp only [h]
  have ht : Tendsto (fun i => x.mass.real (s i)) atTop (𝓝 (x.mass.real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)
  simpa using (tendsto_const_nhds (x := x.mass.real S)).sub ht

lemma tendsto_cell_finset_iUnion [Countable ι] (s : ι → Set α) :
    Tendsto (fun I : Finset ι => x.cell (⋃ i ∈ I, s i)) atTop
      (𝓝 (x.cell (⋃ i, s i))) := by
  have h : Monotone (fun I : Finset ι => ⋃ i ∈ I, s i) := by
    intro I J h
    exact iUnion₂_mono' fun i hi => ⟨i, h hi, Subset.rfl⟩
  have he : (⋃ I : Finset ι, ⋃ i ∈ I, s i) = ⋃ i, s i := by
    ext a
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨{i},i,by simp,h⟩⟩
  simpa only [he] using x.tendsto_cell_iUnion h

lemma cell_finset_iUnion_le (s : ι → Set α) (I : Finset ι) {p : Cell L} :
    x.cell (⋃ i ∈ I, s i) ≤ p ↔ ∀ i ∈ I, x.cell (s i) ≤ p := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I _ ih => simp [cell_union, (x.cell_comm _ _).join_le, ih]

lemma cell_iUnion_le [Countable ι] (s : ι → Set α) {p : Cell L} :
    x.cell (⋃ i, s i) ≤ p ↔ ∀ i, x.cell (s i) ≤ p :=
  ⟨fun h i => (x.cell_mono (subset_iUnion _ i)).trans h, fun h =>
    le_of_tendsto' (x.tendsto_cell_finset_iUnion s) fun I =>
      (x.cell_finset_iUnion_le s I).mpr fun i _ => h i⟩

lemma ev_finset_iUnion (s : ι → Set α) (I : Finset ι) :
    x.ev (⋃ i ∈ I, s i) = ⨆ i ∈ I, x.ev (s i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I _ ih => rw [Finset.set_biUnion_insert, Finset.iSup_insert, ev_union, ih]

lemma ev_iUnion [Countable ι] (s : ι → Set α) :
    x.ev (⋃ i, s i) = ⨆ i, x.ev (s i) := by
  apply le_antisymm _ (iSup_le fun i => x.ev_mono (subset_iUnion s i))
  apply le_of_tendsto' (x.tendsto_cell_finset_iUnion s).yes
  intro I
  rw [yes_cell, ev_finset_iUnion]
  exact iSup₂_le fun i _ => le_iSup (fun i => x.ev (s i)) i

lemma no_cell_finset_iUnion (s : ι → Set α) (I : Finset ι) :
    (x.cell (⋃ i ∈ I, s i)).no = ⨅ i ∈ I, (x.cell (s i)).no := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I _ ih =>
    rw [Finset.set_biUnion_insert, Finset.iInf_insert, cell_union, (x.cell_comm ..).no_join, ih]

lemma no_cell_iUnion [Countable ι] (s : ι → Set α) :
    (x.cell (⋃ i, s i)).no = ⨅ i, (x.cell (s i)).no := by
  apply le_antisymm (le_iInf fun i => (x.cell_mono (subset_iUnion s i)).2)
  apply ge_of_tendsto' (x.tendsto_cell_finset_iUnion s).no
  intro I
  rw [no_cell_finset_iUnion]
  exact le_iInf₂ fun i _ => iInf_le (fun i => (x.cell (s i)).no) i

lemma ev_iInter' [Countable ι] {s : ι → Set α}
    (hs : ∀ i, NullMeasurableSet (s i) x.mass) :
    x.ev (⋂ i, s i) = ⨅ i, x.ev (s i) := by
  simpa [x.no_cell' (.iUnion fun i => (hs i).compl), x.cell_compl' (hs _), yes_cell]
    using x.no_cell_iUnion (fun i => (s i)ᶜ)

lemma ev_iInter [Countable ι] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) :
    x.ev (⋂ i, s i) = ⨅ i, x.ev (s i) :=
  x.ev_iInter' fun i => (hs i).nullMeasurableSet

end

/-! ### Extensionality -/

variable {x} {y : Label L α}

lemma ext_cell (h : ∀ s, MeasurableSet s → x.cell s = y.cell s) : x = y := by
  have hm : x.mass = y.mass := Measure.ext fun s hs => by
    rw [← x.ofReal_len_ev, ← y.ofReal_len_ev, ← yes_cell, h s hs, yes_cell]
  have hr : x.raw = y.raw := funext fun s => funext fun hs => by
    rw [raw_eq, raw_eq, h s hs]
  cases x; cases y
  cases hm; cases hr
  rfl

@[ext (iff := false)]
lemma ext (h : ∀ s, MeasurableSet s → x.ev s = y.ev s) : x = y :=
  ext_cell fun s hs => Cell.ext (h s hs)
    (by rw [x.no_cell hs, y.no_cell hs, h _ hs.compl])

instance [Subsingleton L] : Subsingleton (Label L α) where
  allEq _ _ := ext fun _ _ => Subsingleton.elim ..

variable {C : Set (Set α)}

lemma event_induction (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (P : Set α → Prop)
    (gen : ∀ s ∈ C, P s)
    (empty : P ∅)
    (compl : ∀ s, MeasurableSet s → P s → P sᶜ)
    (union : ∀ s t, MeasurableSet s → MeasurableSet t → P s → P t → P (s ∪ t))
    (mono : ∀ s : ℕ → Set α, Monotone s → (∀ n, MeasurableSet (s n)) →
      (∀ n, P (s n)) → P (⋃ n, s n)) :
    ∀ s, MeasurableSet s → P s := by
  subst hC
  refine MeasurableSpace.generateFrom_induction C (fun s _ => P s)
    (fun t ht _ => gen t ht) empty compl ?_
  intro s hs hp
  rw [← iUnion_accumulate]
  refine mono _ monotone_accumulate (fun n => ?_) ?_
  · exact .iUnion fun i => .iUnion fun _ => hs i
  intro n
  induction n with
  | zero => simpa using hp 0
  | succ n ih =>
    rw [accumulate_succ]
    exact union _ _ (.iUnion fun i => .iUnion fun _ => hs i) (hs _) ih (hp _)

lemma rel_of_generateFrom (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    {P : Cell L → Cell M → Prop} (hc : Cell.ClosedRel P) {z : Label M α}
    (h : ∀ s ∈ C, P (x.cell s) (z.cell s)) : x.Rel P z := by
  refine event_induction hC _ h ?_ ?_ ?_ ?_
  · simpa using hc.compl hc.top
  · intro s hs h
    rw [x.cell_compl hs, z.cell_compl hs]
    exact hc.compl h
  · intro s t _ _ hs ht
    rw [cell_union, cell_union]
    exact hc.compl (hc.meet ((x.cell_comm ..).compl_left.compl_right)
      ((z.cell_comm ..).compl_left.compl_right) (hc.compl hs) (hc.compl ht))
  · intro s hs _ hp
    exact hc.isClosed.mem_of_tendsto
      ((x.tendsto_cell_iUnion hs).prodMk_nhds (z.tendsto_cell_iUnion hs)) (.of_forall hp)

/-- It is enough to compare on generators. Need both yes and no cuts there. -/
lemma ext_generateFrom (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (h : ∀ s ∈ C, x.cell s = y.cell s) : x = y :=
  ext_cell (rel_of_generateFrom hC
    (P := Eq) ⟨rfl, congrArg _, fun _ _ => congrArg₂ _, isClosed_eq continuous_fst continuous_snd⟩ h)

lemma all_of_meas {P : Cell L → Prop} (h : ∀ s, MeasurableSet s → P (x.cell s)) :
    x.All P := by
  intro s
  rw [← x.cell_toMeasurable s]
  exact h _ (measurableSet_toMeasurable ..)

lemma all_of_generateFrom (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    {P : Cell L → Prop} (hc : Cell.Closed P) (h : ∀ s ∈ C, P (x.cell s)) :
    x.All P :=
  all_of_meas (rel_of_generateFrom hC (P := fun p _ => P p) (z := x)
    ⟨hc.top, hc.compl, fun h _ => hc.meet h, hc.isClosed.preimage continuous_fst⟩ h)

/-! ### Preservation and commutation -/

variable {u v : L} {β : Type*} [MeasurableSpace β]

@[simp] lemma preserves_bot (x : Label L α) : x.Preserves ⊥ := fun _ => Cell.preserves_bot _
@[simp] lemma preserves_top (x : Label L α) : x.Preserves ⊤ := fun _ => Cell.preserves_top _

lemma preserves_of_meas (h : ∀ s, MeasurableSet s → (x.cell s).Preserves u) :
    x.Preserves u := all_of_meas (P := fun p => p.Preserves u) h

lemma preserves_of_generateFrom (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (h : ∀ s ∈ C, (x.cell s).Preserves u) : x.Preserves u :=
  all_of_generateFrom hC (Cell.closed_preserves u) h

lemma Preserves.sup (hu : x.Preserves u) (hv : x.Preserves v) : x.Preserves (u ⊔ v) :=
  fun s => (hu s).sup (hv s)
lemma Preserves.inf (hu : x.Preserves u) (hv : x.Preserves v) : x.Preserves (u ⊓ v) :=
  fun s => (hu s).inf (hv s)

lemma isClosed_preserves (x : Label L α) : IsClosed {u | x.Preserves u} := by
  unfold Preserves
  rw [ofPred_forall]
  exact isClosed_iInter fun _ =>
    Cell.isClosed_preserves.preimage (continuous_const.prodMk continuous_id)

@[refl, simp] lemma comm_self (x : Label L α) : x.Comm x := x.cell_comm

variable {z : Label L β}

@[symm] lemma Comm.symm (h : x.Comm z) : z.Comm x := fun t s => (h s t).symm

lemma comm_symm : x.Comm z ↔ z.Comm x := ⟨.symm, .symm⟩

lemma comm_of_meas (h : ∀ s t, MeasurableSet s → MeasurableSet t →
    (x.cell s).Comm (z.cell t)) : x.Comm z := by
  intro s t
  rw [← x.cell_toMeasurable s, ← z.cell_toMeasurable t]
  exact h _ _ (measurableSet_toMeasurable ..) (measurableSet_toMeasurable ..)

lemma Comm.preserves (h : x.Comm z) (t : Set β) : x.Preserves (z.ev t) := fun s => (h s t).1

@[simp] lemma preserves_ev (x : Label L α) (s : Set α) : x.Preserves (x.ev s) :=
  x.comm_self.preserves s

lemma comm_of_preserves (h : ∀ t, MeasurableSet t → x.Preserves (z.ev t)) : x.Comm z := by
  refine comm_of_meas fun s t _ ht => ⟨h t ht s, ?_⟩
  rw [z.no_cell ht]
  exact h _ ht.compl s

lemma closed_comm (z : Label L β) : Cell.Closed (fun p => ∀ t, p.Comm (z.cell t)) :=
  Cell.closed_forall fun _ => Cell.closed_comm _

lemma comm_of_generateFrom (hC : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    {D : Set (Set β)} (hD : ‹MeasurableSpace β› = MeasurableSpace.generateFrom D)
    (h : ∀ s ∈ C, ∀ t ∈ D, (x.cell s).Comm (z.cell t)) : x.Comm z :=
  all_of_generateFrom hC z.closed_comm fun s hs t =>
    (all_of_generateFrom hD (Cell.closed_comm (x.cell s)) (x := z)
      (fun t ht => (h s hs t ht).symm) t).symm

/-! ### Law and constants -/

variable (x)

lemma mass_zero [Subsingleton L] : x.mass = 0 := by
  ext s
  exact x.ev_eq_bot.mp (Subsingleton.elim ..)

lemma law_zero [Subsingleton L] : x.law = 0 := by simp [law, x.mass_zero]

lemma mass_eq_smul_law : x.mass = ENNReal.ofReal (total L) • x.law := by
  rcases subsingleton_or_nontrivial L with _|_
  · simp [x.mass_zero, x.law_zero]
  rw [← x.mass_univ, law, smul_smul, ENNReal.mul_inv_cancel x.mass_univ_pos.ne'
    (measure_ne_top _ _), one_smul]

lemma law_apply (s : Set α) : x.law s = x.mass s / ENNReal.ofReal (total L) := by
  rw [law, mass_univ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma law_real (s : Set α) : x.law.real s = len (x.ev s) / total L := by
  rw [Measure.real, law_apply, ← ofReal_len_ev, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (total_nonneg _), ENNReal.toReal_ofReal (len_nonneg _)]

lemma len_eq_mul_law (s : Set α) : len (x.ev s) = total L * x.law.real s := by
  rw [len_ev, Measure.real, mass_eq_smul_law, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (total_nonneg _)]
  rfl

lemma mass_ac_law : x.mass ≪ x.law :=
  Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

lemma law_ac_mass : x.law ≪ x.mass := fun _ h => by simp [law_apply, h]

lemma ae_law : ae x.law = ae x.mass :=
  le_antisymm x.law_ac_mass.ae_le x.mass_ac_law.ae_le

lemma aemeasurable_law {f : α → β} : AEMeasurable f x.law ↔ AEMeasurable f x.mass :=
  by simp only [AEMeasurable, x.ae_law]

variable {x}

lemma mass_const (a : α) :
    (const a : Label L α).mass = ENNReal.ofReal (total L) • Measure.dirac a := rfl

@[simp] lemma law_const [Nontrivial L] (a : α) :
    (const a : Label L α).law = Measure.dirac a := by
  rw [law, mass_univ, mass_const, smul_smul, ENNReal.inv_mul_cancel _ (by simp), one_smul]
  rw [← (const a : Label L α).mass_univ]
  exact (mass_univ_pos _).ne'

lemma cell_const (hs : MeasurableSet s) (a : α) [Decidable (a ∈ s)] :
    (const a : Label L α).cell s = if a ∈ s then ⊤ else ⊥ := by
  rw [← raw_eq _ hs]
  simp only [const]
  split <;> simp_all

lemma ev_const (hs : MeasurableSet s) (a : α) [Decidable (a ∈ s)] :
    (const a : Label L α).ev s = if a ∈ s then ⊤ else ⊥ := by
  rw [ev, cell_const hs]; split <;> rfl

lemma const_all (a : α) {P : Cell L → Prop} (hp : Cell.Closed P) :
    (const a : Label L α).All P := by
  classical
  refine all_of_meas fun s hs => ?_
  rw [cell_const hs]
  split
  · exact hp.top
  · exact hp.bot

@[simp] lemma const_comm (a : α) (z : Label L β) : (const a).Comm z :=
  const_all a z.closed_comm

@[simp] lemma comm_const (z : Label L β) (a : α) : z.Comm (const a) :=
  (const_comm a z).symm

@[simp] lemma const_preserves (a : α) (u : L) : (const a).Preserves u :=
  const_all a (Cell.closed_preserves u)

lemma eq_const_of_ae {a : α} (h : ∀ᵐ b ∂x.mass, b = a) : x = const a := by
  classical
  refine ext fun s hs => ?_
  rw [ev_const hs]
  split
  · exact (x.ev_eq_top hs).mpr (h.mono fun b hb => by subst b; assumption)
  · rename_i ha
    rw [← x.ev_empty]
    exact x.ev_congr (h.mono fun b hb => by subst b; exact eq_false ha)

lemma eq_const_iff [MeasurableSingletonClass α] (a : α) :
    x = const a ↔ ∀ᵐ b ∂x.mass, b = a := by
  refine ⟨?_, eq_const_of_ae⟩
  rintro rfl
  exact (ev_eq_top _ (measurableSet_singleton a)).mp (by
    classical
    rw [ev_const (measurableSet_singleton a), ite_eq_left (mem_singleton _)])

instance [Nonempty α] : Nonempty (Label L α) :=
  inhabited_iff.mpr fun _ => inferInstance

instance [Subsingleton α] : Subsingleton (Label L α) where
  allEq x y := by
    rcases subsingleton_or_nontrivial L with _|_
    · exact Subsingleton.elim ..
    obtain ⟨a⟩ := x.nonempty_value
    have h (z : Label L α) : z = const a :=
      eq_const_of_ae (.of_forall fun _ => Subsingleton.elim ..)
    rw [h x, h y]

end Label
end OAI.NumberTheory.BSD
