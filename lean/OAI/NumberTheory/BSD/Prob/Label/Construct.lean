module

public import OAI.NumberTheory.BSD.Prob.Label.Map
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Constructors from cuts

Also `IsCutHom` (continuous bounded lattice hom), giving functorial
transport on cells and labels; and `massOn` (mass on a preserved cut).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

namespace Label

lemma exists_measure (m : Set α → ℝ≥0∞) (hempty : m ∅ = 0)
    (hadd : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → m (s ∪ t) = m s + m t)
    (hcont : ∀ s : ℕ → Set α, (∀ i, MeasurableSet (s i)) → Monotone s →
      Tendsto (fun i => m (s i)) atTop (𝓝 (m (⋃ i, s i)))) :
    ∃ μ : Measure α, ∀ s, MeasurableSet s → μ s = m s := by
  refine ⟨Measure.ofMeasurable (fun s _ => m s) hempty ?_, Measure.ofMeasurable_apply⟩
  intro f hf hd
  let s (n : ℕ) := ⋃ i ∈ Finset.range n, f i
  have hs n : MeasurableSet (s n) := .iUnion fun _ => .iUnion fun _ => hf _
  have hmono : Monotone s := fun _ _ h =>
    iUnion₂_mono' fun i hi => ⟨i, Finset.range_mono h hi, Subset.rfl⟩
  have he : (⋃ n, s n) = ⋃ i, f i := by
    ext a
    simp only [s, mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨i+1,i,lt_add_one i,h⟩⟩
  rw [← he]
  refine tendsto_nhds_unique (hcont s hs hmono) ((ENNReal.tendsto_nat_tsum _).congr fun n => ?_)
  induction n with
  | zero => simp [s, hempty]
  | succ n ih =>
    have ds : Disjoint (s n) (f n) := by
      unfold s
      simp only [disjoint_iUnion_left]
      exact fun i hi => hd (Finset.mem_range.mp hi).ne
    have step : s (n+1) = s n ∪ f n := by
      rw [union_comm]
      unfold s; rw [Finset.range_add_one, Finset.set_biUnion_insert]
    rw [Finset.sum_range_succ, ih, step, hadd _ _ (hs n) (hf n) ds]

lemma exists_ev_mass (c : Set α → L) (μ : Measure α) (huniv : c univ = ⊤)
    (hmono : ∀ s t, MeasurableSet s → MeasurableSet t → s ⊆ t → c s ≤ c t)
    (hcompl : ∀ s, MeasurableSet s → IsCompl (c s) (c sᶜ))
    (hlen : ∀ s, MeasurableSet s → ENNReal.ofReal (len (c s)) = μ s) :
    ∃ x : Label L α, x.mass = μ ∧ ∀ s, MeasurableSet s → x.ev s = c s := by
  let p (s) (hs : MeasurableSet s) : Cell L :=
    ⟨c s, c sᶜ, (hcompl s hs).inf_eq_bot, (hcompl s hs).sup_eq_top⟩
  let x : Label L α := {
    mass := μ
    raw := p
    len_raw := hlen _
    raw_univ := Cell.yes_eq_top.mp huniv
    raw_compl := fun _ => Cell.ext rfl (congrArg c (compl_compl _))
    raw_mono := fun {s t hs ht} h => ⟨hmono _ _ hs ht h,
      hmono _ _ ht.compl hs.compl (compl_subset_compl.mpr h)⟩
  }
  exact ⟨x, rfl, fun s hs => congrArg Cell.yes (x.raw_eq hs).symm⟩

lemma exists_ev (c : Set α → L)
    (hempty : c ∅ = ⊥) (huniv : c univ = ⊤)
    (hunion : ∀ s t, MeasurableSet s → MeasurableSet t → c (s ∪ t) = c s ⊔ c t)
    (hinter : ∀ s t, MeasurableSet s → MeasurableSet t → c (s ∩ t) = c s ⊓ c t)
    (hcont : ∀ s : ℕ → Set α, (∀ i, MeasurableSet (s i)) → Monotone s →
      Tendsto (fun i => c (s i)) atTop (𝓝 (c (⋃ i, s i)))) :
    ∃ x : Label L α, ∀ s, MeasurableSet s → x.ev s = c s := by
  obtain ⟨μ,hμ⟩ := exists_measure (fun s => ENNReal.ofReal (len (c s)))
    (by simp [hempty]) (fun s t hs ht hd => by
      rw [hunion s t hs ht, ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), ← len_val,
        ← hinter s t hs ht, hd.inter_eq, hempty, len_bot, zero_add])
    fun s hs hm => (ENNReal.continuous_ofReal.tendsto _).comp (hcont s hs hm).len
  obtain ⟨x,_,hx⟩ := exists_ev_mass c μ huniv
    (fun s t hs ht h => sup_eq_right.mp (by rw [← hunion s t hs ht, union_eq_self_of_subset_left h]))
    (fun s hs => .of_eq
      (by rw [← hinter s _ hs hs.compl, inter_compl_self, hempty])
      (by rw [← hunion s _ hs hs.compl, union_compl_self, huniv]))
    (fun s hs => (hμ s hs).symm)
  exact ⟨x,hx⟩

lemma exists_push (x : Label L α) (f : L → M) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤)
    (hsup : ∀ s t, f (x.ev s ⊔ x.ev t) = f (x.ev s) ⊔ f (x.ev t))
    (hinf : ∀ s t, f (x.ev s ⊓ x.ev t) = f (x.ev s) ⊓ f (x.ev t))
    (hcont : Continuous f) : ∃ y : Label M α, x.Push f y :=
  exists_ev (fun s => f (x.ev s)) (by simp [hbot]) (by simp [htop])
    (fun _ _ _ _ => by rw [ev_union, hsup])
    (fun _ _ _ ht => by rw [x.ev_inter ht, hinf])
    (fun _ _ hm => (hcont.tendsto _).comp (x.tendsto_cell_iUnion hm).yes)

lemma push'_spec {x : Label L α} {f : L → M} {hne} (h : ∃ y, x.Push f y) :
    x.Push f (x.push' f hne) :=
  choose_spec h

end Label

/-- Continuous homomorphism of bounded lattices. -/
structure IsCutHom (f : L → M) : Prop where
  continuous : Continuous f
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  sup (u v) : f (u ⊔ v) = f u ⊔ f v
  inf (u v) : f (u ⊓ v) = f u ⊓ f v

namespace IsCutHom

variable {f : L → M} (h : IsCutHom f)
variable {p q : Cell L} {u : L}
include h

lemma mono : Monotone f := fun _ _ hu => inf_eq_left.mp (by rw [← h.inf, inf_eq_left.mpr hu])

lemma isCompl (p : Cell L) : IsCompl (f p.yes) (f p.no) :=
  .of_eq (by rw [← h.inf, p.inf_eq_bot, h.bot]) (by rw [← h.sup, p.sup_eq_top, h.top])

lemma yes_push (p : Cell L) : (p.push f).yes = f p.yes := Cell.yes_push (h.isCompl p)
lemma no_push (p : Cell L) : (p.push f).no = f p.no := Cell.no_push (h.isCompl p)

lemma push_top : Cell.push ⊤ f = ⊤ :=
  Cell.yes_eq_top.mp ((h.yes_push _).trans h.top)

lemma push_bot : Cell.push ⊥ f = ⊥ :=
  Cell.yes_eq_bot.mp ((h.yes_push _).trans h.bot)

lemma push_compl (p : Cell L) : pᶜ.push f = (p.push f)ᶜ := by
  ext <;> simp [h.yes_push, h.no_push]

lemma push_preserves (hp : p.Preserves u) : (p.push f).Preserves (f u) := by
  rw [Cell.Preserves, h.yes_push, h.no_push, ← h.inf, ← h.inf, ← h.sup, hp]

lemma push_comm (hp : p.Comm q) : (p.push f).Comm (q.push f) := by
  rw [Cell.Comm, h.yes_push, h.no_push]
  exact ⟨h.push_preserves hp.1, h.push_preserves hp.2⟩

lemma push_meet (hp : p.Comm q) : (p.meet q).push f = (p.push f).meet (q.push f) := by
  ext
  · rw [h.yes_push, hp.yes_meet, h.inf, (h.push_comm hp).yes_meet, h.yes_push, h.yes_push]
  · rw [h.no_push, hp.no_meet, h.sup, (h.push_comm hp).no_meet, h.no_push, h.no_push]

lemma continuous_push : Continuous (fun p => Cell.push p f) := by
  refine continuous_iff_continuousAt.mpr fun p => Cell.tendsto_iff.mpr ?_
  simp only [h.yes_push, h.no_push]
  exact ⟨(h.continuous.comp Cell.continuous_yes).tendsto _,
    (h.continuous.comp Cell.continuous_no).tendsto _⟩

lemma closedRel_push : Cell.ClosedRel (fun p q => q = p.push f) where
  top := h.push_top.symm
  compl := by rintro _ _ rfl; exact (h.push_compl _).symm
  meet := by rintro _ _ _ _ hp _ rfl rfl; exact (h.push_meet hp).symm
  isClosed := isClosed_eq continuous_snd (h.continuous_push.comp continuous_fst)

lemma push'_spec (x : Label L α) {hne} : x.Push f (x.push' f hne) :=
  Label.push'_spec (x.exists_push f h.bot h.top (fun _ _ => h.sup ..)
    (fun _ _ => h.inf ..) h.continuous)

lemma push_spec [Nonempty α] (x : Label L α) : x.Push f (x.push f) :=
  h.push'_spec _

abbrev label (h : IsCutHom f) (x : Label L α) : Label M α :=
  x.pushFull f h.bot h.top

lemma spec (x : Label L α) : x.Push f (h.label x) :=
  h.push'_spec _

lemma push_iff_rel {x : Label L α} {y : Label M α} :
    x.Push f y ↔ x.Rel (fun p q => q = p.push f) y :=
  ⟨fun h _ _ => h.cell _, fun k s hs => by rw [Label.ev, k s hs, h.yes_push]; rfl⟩

lemma ev_label (x : Label L α) (s : Set α) : (h.label x).ev s = f (x.ev s) :=
  (h.spec x).ev s

lemma cell_label (x : Label L α) (s : Set α) : (h.label x).cell s = (x.cell s).push f :=
  (h.spec x).cell s

lemma preserves {x : Label L α} (hx : x.Preserves u) : (h.label x).Preserves (f u) := by
  intro s
  rw [h.cell_label]
  exact h.push_preserves (hx s)

variable {β : Type*} [MeasurableSpace β]

lemma comm {x : Label L α} {y : Label L β} (hx : x.Comm y) :
    (h.label x).Comm (h.label y) := by
  intro s t
  rw [h.cell_label, h.cell_label]
  exact h.push_comm (hx s t)

lemma map' (x : Label L α) {g : α → β} (hg : AEMeasurable g x.mass) :
    (h.label x).map g = h.label (x.map g) :=
  ((h.spec x).map' hg).unique (h.spec _)

lemma map (x : Label L α) {g : α → β} (hg : Measurable g) :
    (h.label x).map g = h.label (x.map g) :=
  h.map' x hg.aemeasurable

section Injective

variable (hi : Function.Injective f)
include hi

lemma push_injective : Function.Injective (fun p => Cell.push p f) :=
  fun p q (e : p.push f = q.push f) => Cell.ext (hi (by rw [← h.yes_push, ← h.yes_push, e]))
    (hi (by rw [← h.no_push, ← h.no_push, e]))

lemma label_injective : Function.Injective (h.label (α := α)) :=
  fun _ _ e => Label.ext fun _ _ => hi (by rw [← h.ev_label, ← h.ev_label, e])

lemma push_preserves_iff : (p.push f).Preserves (f u) ↔ p.Preserves u := by
  rw [Cell.Preserves, h.yes_push, h.no_push, ← h.inf, ← h.inf, ← h.sup, hi.eq_iff]
  rfl

lemma push_comm_iff : (p.push f).Comm (q.push f) ↔ p.Comm q := by
  rw [Cell.Comm, h.yes_push, h.no_push, h.push_preserves_iff hi, h.push_preserves_iff hi]
  rfl

lemma preserves_iff {x : Label L α} :
    (h.label x).Preserves (f u) ↔ x.Preserves u := by
  simp only [Label.Preserves, h.cell_label, h.push_preserves_iff hi]

lemma comm_iff {x : Label L α} {y : Label L β} :
    (h.label x).Comm (h.label y) ↔ x.Comm y := by
  simp only [Label.Comm, h.cell_label, h.push_comm_iff hi]


/-- A label lifts through an injective homomorphism as soon as each
event separately lifts. -/
lemma exists_label (y : Label M α)
    (hy : ∀ s, MeasurableSet s → y.ev s ∈ range f) :
    ∃ x : Label L α, h.label x = y := by
  have hy' (s : Set α) : y.ev s ∈ range f := by
    rw [← y.ev_toMeasurable s]; exact hy _ (measurableSet_toMeasurable ..)
  choose c hc using hy'
  have mono : Monotone c := by
    intro s t hs
    apply inf_eq_left.mp
    apply hi
    rw [h.inf, hc, hc]
    exact inf_eq_left.mpr (y.ev_mono hs)
  obtain ⟨x,hx⟩ := Label.exists_ev c
    (hi (by rw [hc, y.ev_empty, h.bot])) (hi (by rw [hc, y.ev_univ, h.top]))
    (fun _ _ _ _ => hi (by rw [hc, h.sup, hc, hc, y.ev_union]))
    (fun _ _ _ ht => hi (by rw [hc, h.inf, hc, hc, y.ev_inter ht]))
    (fun s _ hm => by
      have ht := tendsto_atTop_iSup (show Monotone (fun i => c (s i)) from mono.comp hm)
      have hf : f (⨆ i, c (s i)) = f (c (⋃ i, s i)) := by
        rw [hc (⋃ i, s i)]
        exact tendsto_nhds_unique ((h.continuous.tendsto _).comp ht)
          ((y.tendsto_cell_iUnion hm).yes.congr fun _ => (hc _).symm)
      rwa [← hi hf])
  exact ⟨x, Label.ext fun s hs => by rw [h.ev_label, hx s hs, hc]⟩

end Injective
end IsCutHom

/-! ### Restricting mass to a preserved cut -/

namespace Label

variable {x : Label L α} {u v : L}

private lemma massOn_aux (h : x.Preserves u) (s : Set α) (hs : MeasurableSet s) :
    x.massOn u s = ENNReal.ofReal (len (u ⊓ x.ev s)) := by
  unfold massOn
  split
  · rename_i he
    exact he.choose_spec s hs
  · rename_i he
    exfalso
    refine he (exists_measure _ (by simp) ?_ ?_)
    · intro s t hs ht hd
      have hp := (h s).inf (x.cell_preserves s (s ∪ t))
      have e₁ : (s ∪ t) ∩ s = s := inter_eq_self_of_subset_right subset_union_left
      have e₂ : (s ∪ t) ∩ sᶜ = t := by rw [union_inter_distrib_right, inter_compl_self,
        empty_union, inter_eq_self_of_subset_left hd.symm.subset_compl_right]
      rw [← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), hp.len_eq, yes_cell,
        x.no_cell hs, inf_assoc, inf_assoc, ← x.ev_inter hs, ← x.ev_inter hs.compl, e₁, e₂]
    · intro s _ hm
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.inf_nhds (x.tendsto_cell_iUnion hm).yes).len

lemma Preserves.massOn_apply (h : x.Preserves u) (s : Set α) :
    x.massOn u s = ENNReal.ofReal (len (u ⊓ x.ev s)) := by
  apply le_antisymm
  · rw [← x.ev_toMeasurable s, ← massOn_aux h _ (measurableSet_toMeasurable ..)]
    exact measure_mono (subset_toMeasurable ..)
  · rw [← measure_toMeasurable, massOn_aux h _ (measurableSet_toMeasurable ..)]
    exact ENNReal.ofReal_le_ofReal (len_mono <|
      inf_le_inf_left _ (x.ev_mono (subset_toMeasurable ..)))

lemma Preserves.massOn_real (h : x.Preserves u) (s : Set α) :
    (x.massOn u).real s = len (u ⊓ x.ev s) := by
  rw [Measure.real, h.massOn_apply, ENNReal.toReal_ofReal (len_nonneg _)]

lemma Preserves.massOn_univ (h : x.Preserves u) :
    x.massOn u univ = ENNReal.ofReal (len u) := by simp [h.massOn_apply]

@[simp] lemma massOn_bot (x : Label L α) : x.massOn ⊥ = 0 := by
  ext; simp [x.preserves_bot.massOn_apply]

@[simp] lemma massOn_top (x : Label L α) : x.massOn ⊤ = x.mass := by
  ext; simp [x.preserves_top.massOn_apply, ofReal_len_ev]

lemma massOn_mono (hu : x.Preserves u) (hv : x.Preserves v) (h : u ≤ v) :
    x.massOn u ≤ x.massOn v :=
  fun s => by
    rw [hu.massOn_apply, hv.massOn_apply]
    exact ENNReal.ofReal_le_ofReal (len_mono (inf_le_inf_right _ h))

lemma preserves_of_measure (μ : Measure α)
    (h : ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (len (u ⊓ x.ev s))) :
    x.Preserves u := by
  refine preserves_of_meas fun s hs => Cell.preserves_iff_len.mpr ?_
  rw [x.no_cell hs, yes_cell]
  have e := measure_add_measure_compl (μ := μ) hs
  rw [h s hs, h sᶜ hs.compl, h _ .univ, x.ev_univ, inf_top_eq,
    ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)] at e
  exact le_of_eq ((ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (len_nonneg _) (len_nonneg _)) (len_nonneg _)).mp e).symm

lemma massOn_of_not_preserves (h : ¬x.Preserves u) : x.massOn u = 0 :=
  dite_eq_right (fun ⟨μ,he⟩ => h (preserves_of_measure μ he))

lemma massOn_le (x : Label L α) (u : L) : x.massOn u ≤ x.mass := by
  by_cases h : x.Preserves u
  · rw [← x.massOn_top]
    exact massOn_mono h x.preserves_top le_top
  · rw [massOn_of_not_preserves h]; exact bot_le

lemma massOn_ac (x : Label L α) (u : L) : x.massOn u ≪ x.mass :=
  Measure.absolutelyContinuous_of_le (x.massOn_le u)

lemma massOn_val (hu : x.Preserves u) (hv : x.Preserves v) :
    x.massOn (u ⊓ v) + x.massOn (u ⊔ v) = x.massOn u + x.massOn v := by
  ext s
  rw [Measure.add_apply, Measure.add_apply, (hu.inf hv).massOn_apply,
    (hu.sup hv).massOn_apply, hu.massOn_apply, hv.massOn_apply,
    ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _),
    ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)]
  have e : (u ⊔ v) ⊓ x.ev s = _ := (hu s).sup_inf_yes (hv s)
  rw [yes_cell] at e
  rw [e, ← len_val (u ⊓ x.ev s), inf_inf_inf_comm, inf_idem]

lemma massOn_sup (hu : x.Preserves u) (hv : x.Preserves v) (hd : u ⊓ v = ⊥) :
    x.massOn (u ⊔ v) = x.massOn u + x.massOn v := by
  rw [← massOn_val hu hv, hd, massOn_bot, zero_add]

lemma Preserves.massOn_inf_ev (h : x.Preserves u) (s : Set α) :
    x.massOn (u ⊓ x.ev s) = (x.massOn u).restrict s :=
  Measure.ext fun t ht => by
    rw [(h.inf (x.preserves_ev s)).massOn_apply, Measure.restrict_apply ht,
      h.massOn_apply, x.ev_inter_left ht, inf_assoc, inf_comm (x.ev s)]

lemma massOn_ev (x : Label L α) (s : Set α) :
    x.massOn (x.ev s) = x.mass.restrict s := by
  simpa using x.preserves_top.massOn_inf_ev s

variable {β : Type*} [MeasurableSpace β] {f : α → β}

lemma Preserves.massOn_map' (h : x.Preserves u) (hf : AEMeasurable f x.mass) :
    (x.map f).massOn u = (x.massOn u).map f :=
  Measure.ext fun s hs => by
    rw [(h.map' hf).massOn_apply, x.ev_map' hf hs, ← h.massOn_apply,
      Measure.map_apply_of_aemeasurable (hf.mono_ac (x.massOn_ac u)) hs]

lemma Preserves.massOn_map (h : x.Preserves u) (hf : Measurable f) :
    (x.map f).massOn u = (x.massOn u).map f :=
  h.massOn_map' hf.aemeasurable

/-! ### Mass on an interval -/

/-- Mass on `n` modulo `d`, for preserved cuts. -/
def massBetween (x : Label L α) (d n : L) : Measure α :=
  x.massOn n - x.massOn (n ⊓ d)

lemma massBetween_le (x : Label L α) (d n : L) : x.massBetween d n ≤ x.massOn n :=
  Measure.sub_le

instance (x : Label L α) (d n : L) : IsFiniteMeasure (x.massBetween d n) :=
  isFiniteMeasure_of_le _ (x.massBetween_le d n)

lemma massBetween_ac (x : Label L α) (d n : L) : x.massBetween d n ≪ x.mass :=
  Measure.absolutelyContinuous_of_le ((x.massBetween_le d n).trans (x.massOn_le n))

variable {d n : L}

lemma massBetween_add (hd : x.Preserves d) (hn : x.Preserves n) :
    x.massBetween d n + x.massOn (n ⊓ d) = x.massOn n :=
  Measure.sub_add_cancel_of_le (massOn_mono (hn.inf hd) hn inf_le_left)

lemma massBetween_real (hd : x.Preserves d) (hn : x.Preserves n) (s : Set α) :
    (x.massBetween d n).real s = gap (n ⊓ x.ev s) d := by
  have e := congrArg (fun μ : Measure α => μ.real s) (massBetween_add hd hn)
  rw [gap_eq, eq_sub_iff_add_eq, inf_right_comm n, ← (hn.inf hd).massOn_real, ← hn.massOn_real]
  simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using e

lemma massBetween_apply (hd : x.Preserves d) (hn : x.Preserves n) (s : Set α) :
    x.massBetween d n s = ENNReal.ofReal (gap (n ⊓ x.ev s) d) := by
  rw [← massBetween_real hd hn, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma massBetween_univ (hd : x.Preserves d) (hn : x.Preserves n) :
    x.massBetween d n univ = ENNReal.ofReal (gap n d) := by
  rw [massBetween_apply hd hn, ev_univ, inf_top_eq]

@[simp] lemma massBetween_bot_snd (x : Label L α) (d : L) : x.massBetween d ⊥ = 0 := by
  simp [massBetween]

@[simp] lemma massBetween_bot (x : Label L α) (n : L) : x.massBetween ⊥ n = x.massOn n := by
  simp [massBetween]

lemma massBetween_top (x : Label L α) (d : L) :
    x.massBetween d ⊤ = x.mass - x.massOn d := by simp [massBetween]

lemma massBetween_eq (h : d ≤ n) : x.massBetween d n = x.massOn n - x.massOn d := by
  rw [massBetween, inf_eq_right.mpr h]

lemma massBetween_real' (hd : x.Preserves d) (hn : x.Preserves n) (s : Set α) :
    (x.massBetween d n).real s = gap (n ⊓ x.ev s) (d ⊓ x.ev s) := by
  rw [massBetween_real hd hn, gap_eq, gap_eq, inf_inf_inf_comm, inf_idem,
    inf_right_comm n]

lemma massBetween_triangle (hd : x.Preserves d) (hu : x.Preserves u) (hn : x.Preserves n) :
    x.massBetween d n ≤ x.massBetween u n + x.massBetween d u := by
  intro s
  rw [Measure.add_apply, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (x.massBetween d n).real s ≤
    (x.massBetween u n).real s + (x.massBetween d u).real s
  rw [massBetween_real' hd hn, massBetween_real' hu hn, massBetween_real' hd hu]
  exact gap_triangle ..

lemma massBetween_mono (hd : x.Preserves d) (hn : x.Preserves n)
    (hu : x.Preserves u) (hv : x.Preserves v)
    (le₁ : u ≤ d) (le₂ : n ≤ v) :
    x.massBetween d n ≤ x.massBetween u v := by
  intro s
  rw [massBetween_apply hd hn, massBetween_apply hu hv]
  exact ENNReal.ofReal_le_ofReal (gap_mono (inf_le_inf_right _ le₂) le₁)

lemma massOn_sub_le (hd : x.Preserves d) (hn : x.Preserves n) :
    x.massOn n - x.massOn d ≤ x.massBetween d n :=
  Measure.sub_le_of_le_add (by simpa using massBetween_triangle x.preserves_bot hd hn)

lemma massBetween_restrict (hd : x.Preserves d) (hn : x.Preserves n) (s : Set α) :
    (x.massBetween d n).restrict s = x.massBetween d (n ⊓ x.ev s) :=
  Measure.ext fun t ht => by
    rw [Measure.restrict_apply ht, massBetween_apply hd hn,
      massBetween_apply hd (hn.inf (x.preserves_ev s)), x.ev_inter_left ht,
      ← inf_assoc, inf_right_comm n]

lemma massBetween_map' (hd : x.Preserves d) (hn : x.Preserves n) (hf : AEMeasurable f x.mass) :
    (x.map f).massBetween d n = (x.massBetween d n).map f :=
  Measure.ext fun s hs => by
    rw [massBetween_apply (hd.map' hf) (hn.map' hf), x.ev_map' hf hs,
      ← massBetween_apply hd hn,
      Measure.map_apply_of_aemeasurable (hf.mono_ac (x.massBetween_ac d n)) hs]

lemma massBetween_map (hd : x.Preserves d) (hn : x.Preserves n) (hf : Measurable f) :
    (x.map f).massBetween d n = (x.massBetween d n).map f :=
  massBetween_map' hd hn hf.aemeasurable

end Label
end OAI.NumberTheory.BSD
