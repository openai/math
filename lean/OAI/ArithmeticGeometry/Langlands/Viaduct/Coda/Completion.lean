module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
public import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.Meter.Extend

/-!
# Completing the array

In the rank metric, the positive words are dense in the array law by
recovery. Thus matching edges on a node extend uniquely to a full array label.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open Set MeasurableSpace MeasureTheory
open scoped symmDiff RankMetric

@[expose] public section

abbrev Pic (α β : Type) := α → β → Bool

section
variable {α β : Type}

def lamp (e : α × β) : Set (Pic α β) := {s | s e.1 e.2 = true}

theorem lamp_ms (e : α × β) : MeasurableSet (lamp e) :=
  measurableSet_eq_fun (by fun_prop) measurable_const

theorem see_all {C : Set (Set (Pic α β))}
    (h : ∀ e, MeasurableSet[generateFrom C] (lamp e)) :
    (inferInstance : MeasurableSpace (Pic α β)) ≤ generateFrom C := by
  suffices Measurable[generateFrom C] (@id (Pic α β)) from fun _ hs => this hs
  let := generateFrom C
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have e : (fun s : Pic α β => id s i j) = fun s => if s i j = true then true else false := by
    ext; simp
  rw [e]
  exact measurable_const.ite (h (i, j)) measurable_const

end

end

variable {μ : Measure Pattern} {r : Word → ℝ}

section

def Approx (μ : Measure Pattern) (s : Set Pattern) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Word, μ.real (p.eval light ∆ s) < ε

lemma approx (p : Word) : Approx μ (p.eval light) :=
  fun _ h ↦ ⟨p, by simpa⟩

section
variable [IsFiniteMeasure μ] {s t : Set Pattern}

lemma Approx.union (hs : Approx μ s) (ht : Approx μ t) :
    Approx μ (s ∪ t) := by
  intro ε h
  obtain ⟨p, hp⟩ := hs _ (half_pos h)
  obtain ⟨q, hq⟩ := ht _ (half_pos h)
  refine ⟨.sup p q, (measureReal_mono (union_symmDiff_union_subset ..)).trans_lt ?_⟩
  exact (measureReal_union_le _ _).trans_lt (by linarith)

lemma Approx.inter (hs : Approx μ s) (ht : Approx μ t) :
    Approx μ (s ∩ t) := by
  intro ε h
  obtain ⟨p, hp⟩ := hs _ (half_pos h)
  obtain ⟨q, hq⟩ := ht _ (half_pos h)
  have e : (p.eval light ∩ q.eval light) ∆ (s ∩ t) ⊆ p.eval light ∆ s ∪ q.eval light ∆ t := by
    intro _
    simp only [Set.mem_symmDiff, mem_inter_iff, mem_union]
    tauto
  refine ⟨.inf p q, (measureReal_mono e).trans_lt ?_⟩
  exact (measureReal_union_le _ _).trans_lt (by linarith)

end

lemma word_ms (p : Word) : MeasurableSet (p.eval light) := (word_clopen p).1.measurableSet

def event (μ : Measure Pattern) (p : Word) : MeasuredSets μ := ⟨_, word_ms p⟩

lemma dense (h : ArrayLaw r μ) : DenseRange (event μ) := by
  let := h.prob
  let C := {s | MeasurableSet s ∧ Approx μ s ∧ Approx μ sᶜ}
  have hc : IsSetAlgebra C :=
    { empty_mem := ⟨MeasurableSet.empty, approx .bot, by rw [compl_empty]; exact approx .top⟩
      compl_mem := fun _ hs => ⟨hs.1.compl, hs.2.2, by simpa using hs.2.1⟩
      union_mem := fun _ _ hs ht => ⟨hs.1.union ht.1, hs.2.1.union ht.2.1, by
        rw [compl_union]; exact hs.2.2.inter ht.2.2⟩ }
  have he : (inferInstance : MeasurableSpace Pattern) = generateFrom C := by
    refine le_antisymm (see_all fun e => measurableSet_generateFrom ?_)
      (generateFrom_le fun s hs => hs.1)
    change light e ∈ C
    refine ⟨lamp_ms e, approx (.var e), fun ε hε => ?_⟩
    obtain ⟨p, -, hp⟩ := h.recover e false ε hε
    exact ⟨p, by simpa using hp⟩
  have d : Dense ((SetLike.coe : MeasuredSets μ → Set Pattern) ⁻¹' C) :=
    dense_of_generateFrom_isSetRing hc.isSetRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hc.univ_mem, by simp⟩ he
  intro x
  refine closure_minimal (fun s hs => Metric.mem_closure_iff.mpr ?_) isClosed_closure (d x)
  intro ε hε
  obtain ⟨p, hp⟩ := hs.2.1 ε hε
  exact ⟨_, mem_range_self p, by rw [dist_comm]; exact hp⟩

lemma extend {X Y I : Type} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {x : I → X} (hd : DenseRange x) (y : I → Y)
    (he : ∀ i j, dist (y i) (y j) = dist (x i) (x j)) :
    ∃ f : X → Y, Isometry f ∧ ∀ i, f (x i) = y i := by
  have d : Dense (range x) := hd
  choose ι hι using fun i : range x ↦ i.property
  have h : Isometry (y ∘ ι) := by
    refine isometry_iff_dist_eq.mpr fun i j => ?_
    rw [Function.comp_apply, Function.comp_apply, he, hι, hι]; rfl
  let f := d.extend (y ∘ ι)
  have hc : Continuous f := (d.uniformContinuous_extend h.uniformContinuous).continuous
  have e (i) : f (x i) = y i := by
    refine (d.extend_eq h.continuous ⟨x i, mem_range_self _⟩).trans (dist_eq_zero.mp ?_)
    rw [Function.comp_apply, he, hι]
    exact dist_self _
  refine ⟨f, isometry_iff_dist_eq.mpr (hd.induction_on₂
    (isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)) ?_), e⟩
  intro i j
  rw [e, e, he]

end

variable {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]

public theorem realize [RankCC L] (h : ArrayLaw r μ) (cut : Edge → L)
    (realizes : ∀ p : Word, rk (p.eval cut) = r p) :
    ∃ m : Meter L Pattern, m.measure = μ ∧ ∀ e : Edge, m.cell (light e) = cut e := by
  classical
  let := h.prob
  let := Ranked.metricSpace L
  obtain ⟨f, hf, e⟩ := extend (dense h) (fun p => p.eval cut) (by
    intro p q
    rw [dist_eq_rdist, rdist_eq, MeasuredSets.dist_def, symmDiff_eq_sup_sdiff_inf]
    change rk ((p.sup q).eval cut) - rk ((p.inf q).eval cut)
      = μ.real ((p.eval light ∪ q.eval light) \ (p.eval light ∩ q.eval light))
    rw [measureReal_sdiff (inter_subset_left.trans subset_union_left)
      ((word_ms p).inter (word_ms q)), realizes, realizes, ← h.word, ← h.word]
    rfl)
  let c s := if hs : MeasurableSet s then f ⟨s, hs⟩ else ⊥
  have ce (p : Word) : c (p.eval light) = p.eval cut :=
    (dite_eq_left (word_ms p)).trans (e p)
  obtain ⟨m, hm, k⟩ := Meter.exists_of_rdist μ c (ce .bot) (ce .top) (by
    intro s t hs ht
    unfold c
    erw [dite_eq_left hs, dite_eq_left ht, ← dist_eq_rdist, hf.dist_eq]; rfl)
  exact ⟨m, hm, fun e => (k _ (lamp_ms _)).trans (ce (.var e))⟩

public theorem realize_ext (h : ArrayLaw r μ) {m n : Meter L Pattern}
    (hm : m.measure = μ) (hn : n.measure = μ)
    (e : ∀ i, m.cell (light i) = n.cell (light i)) :
    m = n := by
  let := h.prob
  let := Ranked.metricSpace L
  have hc (m : Meter L Pattern) (hm : m.measure = μ) :
      Continuous (fun s : MeasuredSets μ => m.cell s) := by
    apply Isometry.continuous
    refine isometry_iff_dist_eq.mpr fun s t => ?_
    refine (dist_eq_rdist ..).trans ((m.rdist_cell s.2 t.2).trans ?_)
    rw [hm]
    rfl
  refine Meter.ext fun s hs => (dense h).induction_on
    (p := fun t => m.cell t = n.cell t) ⟨s, hs⟩ (isClosed_eq (hc m hm) (hc n hn)) ?_
  intro p
  change m.cell (p.eval light) = n.cell (p.eval light)
  induction p with
  | var i => exact e i
  | top => exact m.cell_univ.trans n.cell_univ.symm
  | bot => exact m.cell_empty.trans n.cell_empty.symm
  | sup p q hp hq =>
    change m.cell (_ ∪ _) = n.cell (_ ∪ _)
    rw [m.cell_union (word_ms _) (word_ms _), n.cell_union (word_ms _) (word_ms _), hp, hq]
  | inf p q hp hq =>
    change m.cell (_ ∩ _) = n.cell (_ ∩ _)
    rw [m.cell_inter (word_ms _) (word_ms _), n.cell_inter (word_ms _) (word_ms _), hp, hq]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
