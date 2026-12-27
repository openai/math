module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.State
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Event

/-!
# Flat examples

Two chains have a distributive envelope: each chain can be read as
levels of a single score; now use the two-variable event grid.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open SharedCat MeasureTheory Set

variable {L : Type*} [CompleteLattice L]

namespace IsFlatSet
variable {s : Set L}

theorem const (h : IsFlatSet s) (a : ℝ) : RunsIn s (Score.const a) := by
  intro t
  rw [level_const]
  split
  · exact h.top_mem
  · exact h.bot_mem

theorem zero (h : IsFlatSet s) : RunsIn s 0 := h.const 0

theorem scale (h : IsFlatSet s) {f : Score L} (hf : RunsIn s f) (a : ℝ) :
    RunsIn s (f.scale a) := by
  rcases le_or_gt a 0 with h'|h'
  · rw [scale_of_nonpos _ h']
    exact h.zero
  · intro t
    rw [level_scale _ h']
    exact hf _

variable [MetricSpace L] [LengthLattice L]

theorem closure (h : IsFlatSet s) : IsFlatSet (closure s) where
  top_mem := subset_closure h.top_mem
  bot_mem := subset_closure h.bot_mem
  inf_mem hx hy := by
    obtain ⟨_, hx, tx⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨_, hy, ty⟩ := mem_closure_iff_seq_limit.mp hy
    exact mem_closure_iff_seq_limit.mpr ⟨_, fun n => h.inf_mem (hx n) (hy n), tx.inf_nhds ty⟩
  sup_mem hx hy := by
    obtain ⟨_, hx, tx⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨_, hy, ty⟩ := mem_closure_iff_seq_limit.mp hy
    exact mem_closure_iff_seq_limit.mpr ⟨_, fun n => h.sup_mem (hx n) (hy n), tx.sup_nhds ty⟩
  dist hx hy hz := by
    obtain ⟨_, hx, tx⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨_, hy, ty⟩ := mem_closure_iff_seq_limit.mp hy
    obtain ⟨_, hz, tz⟩ := mem_closure_iff_seq_limit.mp hz
    exact tendsto_nhds_unique_of_eventuallyEq (tx.inf_nhds (ty.sup_nhds tz))
      ((tx.inf_nhds ty).sup_nhds (tx.inf_nhds tz))
      (.of_forall fun n => h.dist (hx n) (hy n) (hz n))

variable [CompleteSpace L]

theorem iInf_mem (h : IsFlatSet s) (hc : IsClosed s)
    {ι : Sort*} {x : ι → L} (hx : ∀ i, x i ∈ s) :
    (⨅ i, x i) ∈ s := by
  classical
  have e : (⨅ i, x i) = ⨅ i : PLift ι, x i.down :=
    le_antisymm (le_iInf fun i => iInf_le x i.down)
      (le_iInf fun i => iInf_le (fun i : PLift ι => x i.down) ⟨i⟩)
  rw [e]
  refine hc.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun t => ?_)
  induction t using Finset.induction_on with
  | empty => simpa using h.top_mem
  | @insert i t _ ih => simpa using h.inf_mem (hx i.down) ih

theorem add (h : IsFlatSet s) (hc : IsClosed s) {f g : Score L}
    (hf : RunsIn s f) (hg : RunsIn s g) : RunsIn s (f + g) := by
  intro t
  rw [level_add]
  exact h.iInf_mem hc fun a => h.iInf_mem hc fun b => h.iInf_mem hc fun _ =>
    h.sup_mem (hf a) (hg b)

end IsFlatSet

theorem RunsIn.shift {s : Set L} {f : Score L} (hf : RunsIn s f) (a : ℝ) :
    RunsIn s (f.shift a) :=
  fun _ => hf _

theorem Flat.scale {ι : Type*} {f : ι → Score L} (hf : Flat f) (a : ι → ℝ) :
    Flat (fun i => (f i).scale (a i)) := by
  obtain ⟨s, h, k⟩ := hf
  exact ⟨s, h, fun i => h.scale (k i) (a i)⟩

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]

omit [CompleteSpace L] in
theorem Flat.closed {ι : Type*} {f : ι → Score L} (h : Flat f) :
    ∃ s, IsFlatSet s ∧ IsClosed s ∧ ∀ i, RunsIn s (f i) := by
  obtain ⟨s, h, k⟩ := h
  exact ⟨closure s, h.closure, isClosed_closure, fun i t => subset_closure (k i t)⟩

theorem exists_level_of_chain {s : Set L} (hs : IsChain (· ≤ ·) s) :
    ∃ f : Score L, ∀ x ∈ s, f.level (-size x) = x := by
  let u := insert ⊤ s
  have hu : IsChain (· ≤ ·) u := hs.insert (fun _ _ _ => .inr le_top)
  let I (t : ℝ) := {x : L // x ∈ u ∧ t ≤ -size x}
  let g (t : ℝ) := ⨆ x : I t, x.1
  have hg : Antitone g :=
    fun _ _ h => iSup_mono' fun x => ⟨⟨x.1,x.2.1,h.trans x.2.2⟩,le_rfl⟩
  have e : ⨆ t, g t = ⊤ :=
    top_unique (le_iSup_of_le (-size (⊤ : L))
      (le_iSup_of_le (⟨⊤,mem_insert _ _,le_rfl⟩ : I _) le_rfl))
  have r : ⨅ t, g t = ⊥ := by
    refine bot_unique (iInf_le_of_le 1 (iSup_le fun x => ?_))
    exfalso
    linarith only [x.2.2,size_nonneg x.1]
  refine ⟨ofAnti g hg e r, fun x hx => ?_⟩
  change (⨅ t < -size x, g t) = x
  let w {t : ℝ} (ht : t < -size x) : I t := ⟨x, mem_insert_of_mem _ hx, ht.le⟩
  symm
  refine eq_of_le_of_size_le (le_iInf₂ fun t ht => le_iSup_of_le (w ht) le_rfl) ?_
  by_contra! h
  obtain ⟨a, ha, hb⟩ := exists_between h
  have ht := neg_lt_neg ha
  have : Nonempty (I (-a)) := ⟨w ht⟩
  refine hb.not_ge ((size_mono (iInf₂_le (-a) ht)).trans ?_)
  have hd : Directed (· ≤ ·) (fun x : I (-a) => x.1) := by
    intro x y
    rcases hu.total x.2.1 y.2.1 with h|h
    · exact ⟨y,h,le_rfl⟩
    · exact ⟨x,le_rfl,h⟩
  dsimp [g]
  rw [size_iSup hd]
  exact ciSup_le fun x => neg_le_neg_iff.mp x.2.2

theorem exists_flatPair (f g : Score L) :
    ∃ s, IsFlatSet s ∧ RunsIn s f ∧ RunsIn s g := by
  refine ⟨{x | ∃ t, Event f g x t}, ?_, fun a => ⟨_, Event.fst a⟩, fun a => ⟨_, Event.snd a⟩⟩
  refine ⟨⟨_, Event.univ⟩, ⟨_, Event.empty⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.inter k⟩
  · rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.union k⟩
  · rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩ ⟨_,l⟩
    rw [(h.inter (k.union l)).eq_iff ((h.inter k).union (h.inter l)), inter_union_distrib_left]

theorem exists_flatChain {r : Set L} (hr : IsChain (· ≤ ·) r) (g : Score L) :
    ∃ s, IsFlatSet s ∧ r ⊆ s ∧ RunsIn s g := by
  obtain ⟨f,hf⟩ := exists_level_of_chain hr
  obtain ⟨s,h,k,m⟩ := exists_flatPair f g
  refine ⟨s,h,fun x hx => ?_,m⟩
  rw [← hf x hx]
  apply k

theorem flat_pair (f : Bool → Score L) : Flat f := by
  obtain ⟨s,h,k,m⟩ := exists_flatPair (f false) (f true)
  exact ⟨s,h,Bool.forall_bool.mpr ⟨k,m⟩⟩

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
theorem isFlatSet_insert_top {s : Set L} (hb : ⊥ ∈ s)
    (hi : ∀ x ∈ s, ∀ y ∈ s, x ⊓ y ∈ s)
    (hu : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) :
    IsFlatSet (insert ⊤ s) where
  top_mem := mem_insert ..
  bot_mem := mem_insert_of_mem _ hb
  inf_mem := by
    rintro x y (rfl|h) hy
    · simpa
    rcases hy with rfl|k
    · simpa using mem_insert_of_mem (⊤ : L) h
    exact mem_insert_of_mem _ (hi _ h _ k)
  sup_mem := by
    rintro x y (rfl|h) hy
    · simp
    rcases hy with rfl|k
    · simp
    exact mem_insert_of_mem _ (hu _ h _ k)
  dist := by
    rintro x y z (rfl|h) hy hz
    · simp
    rcases hy with rfl|k
    · simp
    rcases hz with rfl|l
    · simp
    exact hd _ h _ k _ l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
