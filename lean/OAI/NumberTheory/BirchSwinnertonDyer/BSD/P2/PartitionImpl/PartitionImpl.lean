module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Adapted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cells

/-! Proof of common subdivision and cell masses. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace PartitionImpl

open MeasureTheory

lemma measurableSet (c : Cell) : MeasurableSet c.set := by
  cases c with
  | place F v => exact ((measurableSet_singleton v).preimage
      (AbsPlace.continuous_res F).measurable).inl_image
  | time c => exact c.measurableSet_set.inr_image

lemma measure_set (c : Cell) : Label.μ c.set = ENNReal.ofReal c.mass := by
  rw [Label.measure]
  cases c with
  | place F v =>
    simp [Cell.set, Sum.inl_injective.preimage_image]
  | time c =>
    simp [Cell.set, Sum.inr_injective.preimage_image, TimeCell.measure_set]

/-- Finite tests at a prospective level F, not yet assuming p descends. -/
private structure Tests (F : Level) (p : Pole) (s : Finset (Place F)) (t : Finset TimeCell) : Prop where
  place {x : AbsPlace} : x.res F ∉ s → p (.inl x) = 0
  level : ∀ c ∈ t, c.F ≤ F
  time {z : TimeAxis} : (∀ c ∈ t, z ∉ c.set) → p (.inr z) = 0
  const {z w : TimeAxis} : z.g = w.g → (∀ c ∈ t, z ∈ c.set ↔ w ∈ c.set) →
    p (.inr z) = p (.inr w)

private lemma exists_tests (F : Level) (p : Pole) : ∃ s t, Tests F p s t := by
  classical
  induction p using Pole.induction_gen with
  | zero => exact ⟨∅,∅,fun _ => rfl, by simp, fun _ => rfl, fun _ _ => rfl⟩
  | cell c =>
    cases c with
    | place L v =>
      refine ⟨(F.finite_base (v.below ℚ)).toFinset, ∅, ?_, by simp, by simp, by simp⟩
      intro x hx
      have hn : x.res L ≠ v := by
        rintro rfl
        exact hx (by simp)
      simp [hn]
    | time c =>
      let d (g : F.G) : TimeCell := ⟨F, g, c.a, c.b, c.lt⟩
      refine ⟨∅, Finset.univ.image d, by simp, by simp [d], ?_, ?_⟩
      · intro z hz
        have hn : z ∉ c.set := fun h =>
          hz (d (F.res z.g)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ⟨h.1, rfl⟩
        simp [hn]
      · intro z w hg h
        have ht := h (d (F.res w.g)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        simp only [TimeCell.mem_set, d, hg, and_true] at ht
        simp [Cell.pole_apply, TimeCell.mem_set, hg, ht]
  | base v =>
    refine ⟨(F.finite_base v).toFinset, ∅, ?_, by simp, by simp, by simp⟩
    intro x hx
    simp at hx
    simp [Pole.atBase_inl, hx]
  | pin p ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_, _, h.place, h.level, by simp, by simp⟩
  | anchor p ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨∅, _, by simp, h.level, h.time, h.const⟩
  | map₂ f hf p q ih ik =>
    obtain ⟨s,t,h⟩ := ih
    obtain ⟨s',t',k⟩ := ik
    refine ⟨s ∪ s', t ∪ t', ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, not_or] at hx
      rw [Pole.map₂_apply, h.place hx.1, k.place hx.2, hf]
    · intro c hc
      exact (Finset.mem_union.mp hc).elim (h.level c) (k.level c)
    · intro z hz
      rw [Pole.map₂_apply, h.time (fun c hc => hz c (Finset.mem_union_left _ hc)),
        k.time (fun c hc => hz c (Finset.mem_union_right _ hc)), hf]
    · intro z w hg hz
      rw [Pole.map₂_apply, Pole.map₂_apply,
        h.const hg (fun c hc => hz c (Finset.mem_union_left _ hc)),
        k.const hg (fun c hc => hz c (Finset.mem_union_right _ hc))]

theorem exists_partition_level (s : Finset Pole) (F : Level) (hs : ∀ p ∈ s, p.AtLevel F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Cell.Partition t F ∧ (∀ p ∈ s, p.Adapted t) ∧ (∀ c ∈ t, Cell.dur c ≤ ε) := by
  classical
  choose A B h using exists_tests F
  obtain ⟨t,ht,hd,hr,hc⟩ := TimeCell.exists_partition F (s.biUnion B) (by
    intro c h'
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp h'
    exact (h p).level c hp) hε
  let u := (s.biUnion A).image (Cell.place F) ∪ t.image Cell.time
  have mem (c) : c ∈ u ↔
      (∃ v ∈ s.biUnion A, Cell.place F v = c) ∨ (∃ d ∈ t, Cell.time d = c) := by
    unfold u
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  have uniq {c d : Cell} (hu : c ∈ u) (hu' : d ∈ u) {x} (hx : x ∈ c.set) (hy : x ∈ d.set) :
      c = d := by
    cases x with
    | inl x =>
      rcases (mem _).mp hu with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
      · rcases (mem _).mp hu' with ⟨w,_,rfl⟩|⟨_,_,rfl⟩
        · simp only [Cell.inl_mem_place] at hx hy
          rw [← hx, ← hy]
        · simp at hy
      · simp at hx
    | inr z =>
      rcases (mem _).mp hu with ⟨_,_,rfl⟩|⟨c,hc,rfl⟩
      · simp at hx
      rcases (mem _).mp hu' with ⟨_,_,rfl⟩|⟨d,hd',rfl⟩
      · simp at hy
      simp only [Cell.inr_mem_time] at hx hy
      have : c = d := by_contra fun hn => Set.disjoint_left.mp (hd hc hd' hn) hx hy
      rw [this]
  refine ⟨u, ⟨?_, fun _ h₁ _ h₂ hn =>
    Set.disjoint_left.mpr (fun _ hx hy => hn (uniq h₁ h₂ hx hy))⟩, ?_, ?_⟩
  · intro c hc'
    rcases (mem _).mp hc' with ⟨_,_,rfl⟩|⟨_,hd,rfl⟩
    · rfl
    · exact (ht _ hd).1
  · intro p hp
    have memB {c} (h : c ∈ B p) : c ∈ s.biUnion B := Finset.mem_biUnion.mpr ⟨p,hp,h⟩
    constructor
    · rintro (x|z) hout
      · exact (h p).place fun hx => hout (.place F (x.res F))
          ((mem _).mpr (.inl ⟨_, Finset.mem_biUnion.mpr ⟨p,hp,hx⟩, rfl⟩)) (by simp)
      · apply (h p).time
        intro c hc' hx
        obtain ⟨d,hd,hx⟩ := Set.mem_iUnion₂.mp (hc _ (memB hc') hx)
        exact hout (.time d) ((mem _).mpr (.inr ⟨_,hd,rfl⟩)) (by simpa)
    · intro d dh x hx
      rcases (mem _).mp dh with ⟨v,_,rfl⟩|⟨d,hd,rfl⟩
      · cases x with
        | inr => simp at hx
        | inl x =>
          apply (hs p hp).place
          simpa using hx
      cases x with
      | inl => simp at hx
      | inr z =>
        simp only [Cell.inr_mem_time] at hx
        let w : TimeAxis := ⟨d.mid, z.g⟩
        have hw : w ∈ d.set := ⟨d.center_mem.1, hx.2⟩
        refine ((h p).const (z := z) (w := w) rfl ?_).trans ((hs p hp).time ?_)
        · intro c hc'
          rcases hr c (memB hc') d hd with h | h
          · exact iff_of_false (Set.disjoint_left.mp h hx) (Set.disjoint_left.mp h hw)
          · exact iff_of_true (h.2 hx) (h.2 hw)
        · rw [← (ht d hd).1]
          exact TimeType.ext rfl (hw.2.trans d.res_center_g.symm)
  · intro c hc'
    rcases (mem _).mp hc' with ⟨_,_,rfl⟩|⟨_,hd,rfl⟩
    · exact hε.le
    · exact (ht _ hd).2.1

end PartitionImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
