module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Twin

/-!
# Rectangular slot along two widenings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Off-mark movement in two pins. -/
def Passage (x y : ℕ) (p q : P) (d e : Cost P) : Prop :=
  ∃ a b : P, Apart p a ∧ Apart q b ∧ e = d + poi x a + poi y b

variable {x y : ℕ} {p q : P} {d e : Cost P}

namespace Passage

lemma refl (hp : 0 ≤ p) (hq : 0 ≤ q) : Passage x y p q d d :=
  ⟨_, _, .zero hp, .zero hq, by simp⟩

lemma shift {t : Cost P} (h : Passage x y p q d e) : Passage x y p q (d+t) (e+t) := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  exact ⟨_, _, hp, hq, by rw [add_right_comm _ _ t, add_right_comm d _ t]⟩

lemma swap (h : Passage x y p q d e) : Passage y x q p d e := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  exact ⟨_, _, hq, hp, add_right_comm ..⟩

variable [IsOrderedAddMonoid P]

lemma le (h : Passage x y p q d e) : d ≤ e := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  rw [add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (poi_nonneg.mpr hp.snd) (poi_nonneg.mpr hq.snd))

lemma trans {t : Cost P} (h : Passage x y p q d e) (h' : Passage x y p q e t) :
    Passage x y p q d t := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  obtain ⟨a',b',hp',hq',rfl⟩ := h'
  exact ⟨_, _, hp.add hp', hq.add hq', by
    rw [add_right_comm _ (poi y b) (poi x a'), map_add, map_add]
    simp only [add_assoc]⟩

lemma scale [PosSMulMono ℝ P] (h : Passage x y p q d e)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Passage x y (s • p) (t • q) d e := by
  obtain ⟨a,b,hp,hq,he⟩ := h
  exact ⟨_, _, (hp.symm.smul hs).symm, (hq.symm.smul ht).symm, he⟩

end Passage

namespace Dock

variable [IsOrderedAddMonoid P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ} (H : Dock A w E W c)

include H

lemma twin_pullback (hne : x ≠ y) (h : Passage x y p q d e)
    (hx : A.width p ≤ A.wide w (.inl x) d) (hy : A.width q ≤ A.wide w (.inl y) d) :
    W d ⊓ twin W e (poi x p) (poi y q) ≤ twin W d (poi x p) (poi y q) := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  rintro z ⟨hz, ke⟩
  apply H.twin_pull hne hp hq.fst hx
  refine ⟨hz, ?_⟩
  rw [twin_comm] at ke ⊢
  have hy' : A.width q ≤ A.wide w (.inl y) (d + poi x a) := by
    rwa [wide_add_ne _ _ _ hne.symm]
  exact H.twin_pull hne.symm hq hp.fst hy' ⟨H.extend hp.snd hz, ke⟩

lemma twin_span (hne : x ≠ y) (h : Passage x y p q d e)
    (hx : A.width p ≤ A.wide w (.inl x) d) (hy : A.width q ≤ A.wide w (.inl y) d) :
    W e ≤ W d ⊔ twin W e (poi x p) (poi y q) := by
  obtain ⟨a,b,hp,hq,rfl⟩ := h
  have hy' : A.width q ≤ A.wide w (.inl y) (d + poi x a) := by
    rwa [wide_add_ne _ _ _ hne.symm]
  refine (H.stair hq hy').trans (sup_le ((H.stair hp hx).trans (sup_le le_sup_left ?_))
    (le_sup_of_le_right le_sup_right))
  have h' : d + poi x a ≤ d + poi x a + poi y b :=
    le_add_of_nonneg_right (poi_nonneg.mpr hq.snd)
  exact (H.mono (sub_le_sub h' le_rfl)).trans (le_sup_of_le_right le_sup_left)

lemma twin_disj (hne : x ≠ y) (h : Passage x y p q d e)
    (hx : A.width p = A.wide w (.inl x) d) (hy : A.width q = A.wide w (.inl y) d) :
    Disjoint (W d) (twin W e (poi x p) (poi y q)) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  refine (H.twin_pullback hne h hx.le hy.le).trans (sup_le ?_ ?_)
  · exact (H.bot (x := x) (by rw [wide_sub, hx, sub_self])).le
  · exact (H.bot (x := y) (by rw [wide_sub, hy, sub_self])).le

end Dock

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
