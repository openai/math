module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Hall

/-!
Transfer along witnesses for eligible propagation between coin marks.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (K) (q : Bells I)

abbrev pinPair (x y : ℕ) (a b : Ink I) : Set (HD I K) :=
  {mark x (ink K q a), mark y (ink K q b)}

lemma coin (a : Ink I) : RingsCoin q a.1 (ink K q a) := (draw a.1).tagPrime q

lemma ink_nonneg (a : Ink I) : 0 ≤ ink K q a := HP.tagPrime_nonneg q a.2

lemma stamps (p : Panel K) : Stamps (p.bed I) (ink K q) where
  nonneg _ := ink_nonneg ..
  top b := ⟨⟨b ⊔ 0, le_sup_right⟩, le_sup_left.trans (HP.width_tagPrime q (b ⊔ 0)).ge⟩
  add a b := ⟨⟨a.1+b.1, add_nonneg a.2 b.2⟩, HP.tagPrime_add ..⟩

end

variable {q : Bells I} {x y : ℕ} {E : HS I K}

lemma run (weft : F.HBasicWeft) (tower : TowerAPI K) (qp : Portable q) (ne : x ≠ y)
    (nn : 0 ≤ E) (sh : E.Short) (a : Ink I) :
    ∃ b : Ink I, F.Relay (mark x (ink K q a)) (seam x y E) (mark y (ink K q b)) := by
  obtain ⟨c,n,g⟩ := tower.erase qp a.2 nn sh
  refine ⟨⟨c,n⟩, ?_⟩
  have safe := SafeCuts.seam_mark (z := x) ne nn (ink_nonneg K q a) sh
  exact ⟨weft.monic safe, weft.guard safe (g le_rfl (coin ..) (coin ..) ne)⟩

namespace Hall

variable (H : Hall F)
include H

lemma cross (qp : Portable q) (ne : x ≠ y)
    (nn : 0 ≤ E) (sh : E.Short) (a : Ink I) :
    ∃ b, F.Covers (pinPair K q x y a b) {seam x y E, mark x (ink K q a)} := by
  obtain ⟨b,r⟩ := run H.toHBasicWeft H.tower qp ne nn sh a
  refine ⟨b, Covers.ofGuards ?_⟩
  rintro _ (rfl|h) hn
  · exact F.guard_mem (by simp) hn
  · rw [Set.mem_singleton_iff.mp h]
    exact r.guard

lemma port {a b : Ink I} (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short)
    (h : Hails q a.1 b.1 E) : F.Covers {seam x y E} (pinPair K q x y a b) :=
  .singleton (H.guard (.marks ne (ink_nonneg ..) (ink_nonneg ..))
    (H.tower.port nn sh h ne a.2 b.2 (coin ..) (coin ..)))

lemma waive_pin {p : HP I K} {z : ℕ} (hz : z = x ∨ z = y)
    (apart : ∀ a, p ⊓ ink K q a = 0)
    (a b : Ink I) :
    F.Waive (pinPair K q x y a b) (mark z p) := by
  rcases hz with rfl|rfl
  · exact (H.covered z (apart a)).waive.cut (Set.singleton_subset_iff.mpr (by simp [pinPair]))
  · exact (H.covered z (apart b)).waive.cut (Set.singleton_subset_iff.mpr (by simp [pinPair]))

end Hall

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
