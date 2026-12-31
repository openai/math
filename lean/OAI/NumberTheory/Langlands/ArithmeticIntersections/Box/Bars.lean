module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-! Elementary lemmas on rectangles in a box. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Set

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] {L : ℝ}

namespace Box

variable (B : Box L) {s t : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t)
  {z : TimeGroup G}

lemma bar_mem (hz : z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s) :
    B.bar hs z = B.age :=
  (Profile.bar_mem hs _ (show z ∈ TimeGroup.rect B.band.lo B.band.hi s from hz)).trans
    (max_eq_left B.pos.le)

lemma bar_notMem (hz : ¬ (z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s)) :
    B.bar hs z = 0 := Profile.bar_notMem hs _ hz

lemma bar_pos_iff :
    0 < B.bar hs z ↔ z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s := by
  refine ⟨?_, fun h ↦ (bar_mem B hs h).symm ▸ B.pos⟩
  contrapose
  exact fun h ↦ not_lt.mpr (bar_notMem B hs h).le

lemma bar_empty : B.bar (G := G) .empty = 0 := by
  ext z
  exact B.bar_notMem _ (by simp)

variable {B C D : Box L}

lemma bar_mono (h : B ≤ C) (h' : s ⊆ t) : B.bar hs ≤ C.bar ht := by
  intro z
  by_cases hz : z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s
  · rw [bar_mem _ _ hz, bar_mem]
    · exact h.2
    exact ⟨Ioc_subset_Ioc h.1.1 h.1.2 hz.1, h' hz.2⟩
  · rw [bar_notMem _ _ hz]
    exact (C.bar ht).nonneg _

lemma profile_mono (h : B ≤ C) : B.profile (G := G) ≤ C.profile :=
  bar_mono _ _ h subset_rfl

lemma bar_le_profile : B.bar hs ≤ B.profile :=
  bar_mono _ _ le_rfl (subset_univ _)

lemma disjoint_bar (h : Disjoint (B.bar hs) (C.bar ht)) :
    Disjoint B.band.region C.band.region ∨ Disjoint s t := by
  by_contra! hf
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hf.1
  obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp hf.2
  let z : TimeGroup G := (Multiplicative.ofAdd x, g)
  have H : 0 < (B.bar hs ⊓ C.bar ht) z :=
    lt_min ((bar_pos_iff ..).mpr ⟨hx,hg⟩) ((bar_pos_iff ..).mpr ⟨hx',hg'⟩)
  rw [h.eq_bot] at H
  exact lt_irrefl (0:ℝ) H

/-- Intersection of boxes, if the bands overlap. -/
lemma overlap (B C : Box L) (h : ¬ Disjoint B.band.region C.band.region) :
    ∃ D : Box L, D ≤ B ∧ D ≤ C ∧ D.band.region = B.band.region ∩ C.band.region ∧
      D.age = min B.age C.age := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp h
  let I : FBand L :=
    ⟨max B.band.lo C.band.lo, min B.band.hi C.band.hi,
      (max_lt hx.1 hx'.1).trans_le (le_min hx.2 hx'.2),
      (sub_le_sub (min_le_left ..) (le_max_left ..)).trans B.band.short⟩
  exact ⟨⟨I, min B.age C.age, lt_min B.pos C.pos⟩,
    ⟨⟨le_max_left .., min_le_left ..⟩, min_le_left ..⟩,
    ⟨⟨le_max_right .., min_le_right ..⟩, min_le_right ..⟩,
    (Ioc_inter_Ioc ..).symm, rfl⟩

lemma bar_inf (B C : Box L) :
    B.bar hs ⊓ C.bar ht = 0 ∨
      ∃ D : Box L, D ≤ B ∧ D ≤ C ∧ B.bar hs ⊓ C.bar ht = D.bar (hs.inter ht) := by
  by_cases h : Disjoint B.band.region C.band.region
  · left
    refine le_antisymm (fun z => not_lt.mp fun hz => ?_) bot_le
    exact disjoint_left.mp h ((bar_pos_iff ..).mp (lt_min_iff.mp hz).1).1
      ((bar_pos_iff ..).mp (lt_min_iff.mp hz).2).1
  right
  obtain ⟨D,hD,hD',he,ha⟩ := B.overlap C h
  refine ⟨D,hD,hD',le_antisymm ?_ (le_inf (bar_mono _ _ hD inter_subset_left)
    (bar_mono _ _ hD' inter_subset_right))⟩
  intro z
  rw [Profile.inf_apply]
  by_cases hz : 0 < min (B.bar hs z) (C.bar ht z)
  · have hz₁ := (bar_pos_iff ..).mp (lt_min_iff.mp hz).1
    have hz₂ := (bar_pos_iff ..).mp (lt_min_iff.mp hz).2
    rw [bar_mem _ _ hz₁, bar_mem _ _ hz₂, bar_mem D, ha]
    exact ⟨he.symm ▸ (show _ ∈ B.band.region ∩ C.band.region from ⟨hz₁.1,hz₂.1⟩),
      hz₁.2,hz₂.2⟩
  exact (not_lt.mp hz).trans ((D.bar _).nonneg _)

lemma profile_inf (B C : Box L) :
    B.profile (G := G) ⊓ C.profile = 0 ∨
      ∃ D : Box L, D ≤ B ∧ D ≤ C ∧ B.profile (G := G) ⊓ C.profile = D.profile := by
  simpa only [profile, inter_self] using bar_inf (G := G) .univ .univ B C

end Box
end OAI.NumberTheory.Langlands.ArithmeticIntersections
