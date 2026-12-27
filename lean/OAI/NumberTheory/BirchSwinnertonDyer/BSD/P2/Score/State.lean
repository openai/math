module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open SharedCat MeasureTheory Set

variable {L : Type*} [CompleteLattice L]

structure IsFlatSet (s : Set L) : Prop where
  top_mem : ⊤ ∈ s
  bot_mem : ⊥ ∈ s
  inf_mem {x y} : x ∈ s → y ∈ s → x ⊓ y ∈ s
  sup_mem {x y} : x ∈ s → y ∈ s → x ⊔ y ∈ s
  dist {x y z} : x ∈ s → y ∈ s → z ∈ s → x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

@[expose] def RunsIn (s : Set L) (f : Score L) : Prop := ∀ t : ℝ, f.level t ∈ s

variable {ι κ : Type*}

/-- All levels lie in a common (bounded) distributive sublattice. -/
@[expose] def Flat (f : ι → Score L) : Prop :=
  ∃ s, IsFlatSet s ∧ ∀ i, RunsIn s (f i)

theorem Flat.comp {f : ι → Score L} (h : Flat f) (g : κ → ι) :
    Flat (fun i => f (g i)) := by
  obtain ⟨s,h,k⟩ := h
  exact ⟨s,h,fun i => k _⟩

variable {Ω : Type*}
variable (f : ι → Score L) (X : ι → Ω → ℝ)

/-- An interval node and its footprint in the model law, by successive
binary grades. `hit` is the yes branch `X ≥ t` (interval below the
present cut), `miss` is the no branch. -/
inductive Node : L → L → Set Ω → Prop
  | root : Node ⊥ ⊤ univ
  | hit {a b s} : Node a b s → ∀ (i : ι) (t : ℝ),
      Node a (((f i).level t ⊓ b) ⊔ a) (s ∩ {ω | t ≤ X i ω})
  | miss {a b s} : Node a b s → ∀ (i : ι) (t : ℝ),
      Node (((f i).level t ⊓ b) ⊔ a) b (s ∩ {ω | X i ω < t})

variable {f X}

theorem Node.le {a b : L} {s : Set Ω} (h : Node f X a b s) : a ≤ b := by
  induction h with
  | root => exact bot_le
  | hit => exact le_sup_right
  | miss _ _ _ ih => exact sup_le inf_le_right ih

theorem Node.uncomp {a b : L} {s : Set Ω} (g : κ → ι)
    (h : Node (fun i => f (g i)) (fun i => X (g i)) a b s) :
    Node f X a b s := by
  induction h with
  | root => exact .root
  | hit _ i t ih => exact ih.hit (g i) t
  | miss _ i t ih => exact ih.miss (g i) t

variable [MeasurableSpace Ω]

theorem Node.nullMeasurableSet {μ : Measure Ω} {a b : L} {s : Set Ω}
    (h : Node f X a b s) (hm : ∀ i, AEMeasurable (X i) μ) :
    NullMeasurableSet s μ := by
  induction h with
  | root => exact .univ
  | hit _ i t ih => exact ih.inter ((hm i).nullMeasurable measurableSet_Ici)
  | miss _ i t ih => exact ih.inter ((hm i).nullMeasurable measurableSet_Iio)

theorem Node.measurableSet {a b : L} {s : Set Ω}
    (h : Node f X a b s) (hm : ∀ i, Measurable (X i)) :
    MeasurableSet s := by
  induction h with
  | root => exact .univ
  | hit _ i t ih => exact ih.inter (hm i measurableSet_Ici)
  | miss _ i t ih => exact ih.inter (hm i measurableSet_Iio)

variable [MetricSpace L] [LengthLattice L]
variable (f X) (μ : Measure Ω)

/-- The model answers every sequence of queries correctly, including
total mass. -/
@[expose] def Coherent : Prop :=
  ∀ ⦃a b s⦄, Node f X a b s → size b - size a = μ.real s

variable {f X μ}

theorem Coherent.comp (h : Coherent f X μ) (g : κ → ι) :
    Coherent (fun i => f (g i)) (fun i => X (g i)) μ :=
  fun _ _ _ k => h (Node.uncomp g k)

theorem Coherent.total (h : Coherent f X μ) :
    size (⊤ : L) = μ.real univ := by simpa using h Node.root

theorem Coherent.level (h : Coherent f X μ) (i : ι) (t : ℝ) :
    size ((f i).level t) = μ.real {ω | t ≤ X i ω} := by simpa using h (Node.root.hit i t)

theorem Coherent.level_inf (h : Coherent f X μ) (i j : ι) (s t : ℝ) :
    size ((f i).level s ⊓ (f j).level t) =
      μ.real ({ω | s ≤ X i ω} ∩ {ω | t ≤ X j ω}) := by
  rw [inf_comm]
  simpa using h ((Node.root.hit i s).hit j t)

theorem Coherent.join [IsFiniteMeasure μ] (h : Coherent f X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) (s : Finset ι) (t : ι → ℝ) :
    size (s.sup (fun i => (f i).level (t i))) = μ.real {ω | ∃ i ∈ s, t i ≤ X i ω} := by
  classical
  have hn : Node f X (s.sup (fun i => (f i).level (t i))) ⊤
      ({ω | ∃ i ∈ s, t i ≤ X i ω}ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Node.root (f := f) (X := X))
    | @insert i s _ ih =>
      have e : {ω | ∃ j ∈ insert i s, t j ≤ X j ω}ᶜ =
          {ω | ∃ j ∈ s, t j ≤ X j ω}ᶜ ∩ {ω | X i ω < t i} := by
        ext
        simp only [mem_compl_iff, _root_.Set.mem_ofPred_eq, Finset.mem_insert, or_and_right, exists_or,
          exists_eq_left, not_or, not_le, mem_inter_iff]
        exact and_comm
      rw [e]
      simpa using ih.miss i (t i)
  have hl := h hn
  have hk := hn.nullMeasurableSet hm
  rw [h.total] at hl
  have hz := measureReal_compl₀ hk
  rw [compl_compl] at hz
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
