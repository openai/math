module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

/-!
# The concrete law of allowances is OK
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

lemma fresh_bar {p : Pole K} (hp : 0 ≤ p) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ w : ℝ, 0 ≤ w →
      let q := Pole.anchor (Anchor.bar K t (t+1) w)
      0 ≤ q ∧ q ⊓ p = 0 ∧ Pole.width q = w := by
  obtain ⟨C,hC⟩ := p.2.support_time
  refine ⟨C+1, fun t ht w hw => ?_⟩
  let a := Anchor.bar K t (t+1) w
  have ha : 0 ≤ a := by
    intro x; change 0 ≤ a x; simp only [a, Anchor.bar_apply]
    split
    · exact hw
    · exact le_rfl
  refine ⟨Pole.anchor_nonneg _ |>.mpr ha, Prod.ext (inf_eq_left.mpr hp.1) ?_, by simp⟩
  apply Voice.ext
  intro x
  change a x ⊓ p.2 x = 0
  simp only [a, Anchor.bar_apply]
  split
  next hx =>
    have : p.2 x = 0 := by
      by_contra h
      linarith [hx.1, le_trans (le_abs_self _) (hC x h)]
    rw [this, inf_eq_right.mpr hw]
  next => exact inf_eq_left.mpr (hp.2 x)

namespace Packets

variable (P : Packets K) {b : ℕ → ℝ}

lemma ok (hb : 0 ≤ b) : (P.bed b).OK where
  pole_mono := Pole.width_mono
  mass_mono := Seam.mass_mono
  rug_nonneg := fun _ => le_rfl
  calm := Set.finite_empty.subset (fun i h => absurd (hb i) h)
  free := P.allows_zero
  cover x := by
    obtain ⟨v,h⟩ := P.allows x zero_lt_one
    exact ⟨(1,v),⟨h.nonneg,h.flip.nonneg⟩,h⟩
  fresh p u hp hu := by
    obtain ⟨T,h⟩ := fresh_bar hp
    exact ⟨_,h T le_rfl u hu⟩

lemma cold_of_null (I : Set ℕ) (d : Paint K)
    (hn : ∀ r ∈ Pair.within I, d.2 r ∈ P.null)
    (hw : ∀ i ∈ I, (P.bed b).w d i ≤ 0) : (P.bed b).Cold I d :=
  ⟨0, ⟨le_rfl, fun r hr => allows_of_null (hn r hr)⟩, by simpa using hw⟩

lemma hot_of_null (I : Set ℕ) (d : Paint K)
    (hn : ∀ r ∈ Pair.within I, d.2 r ∈ P.null)
    (hw : ∀ i ∈ I, 0 ≤ (P.bed b).w d i) : (P.bed b).Hot I d :=
  ⟨0, ⟨le_rfl, fun r hr => allows_of_null (hn r hr)⟩, by simpa using hw⟩

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
