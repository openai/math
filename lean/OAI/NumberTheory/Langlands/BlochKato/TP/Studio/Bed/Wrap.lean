module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

/-!
# Paid spectator widths

`Wrap I d` asks for an allowance payment on all seams globally
such that spectator widths (outside I) meet their dues.
It lets active axes vary arbitrarily, including seams internal
to the active axes. Useful for local comparisons on a contact.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

variable {P S B : Type} [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [PartialOrder S] [Turn S] [Lattice B]
  (t : Bed P S B)

def Wrap (I : Set ℕ) (d : Twist P S) : Prop :=
  ∃ σ, t.Pays Set.univ d.2 σ ∧ ∀ i ∉ I, t.due σ i ≤ t.w d i

variable {t} {I J : Set ℕ} {d d' : Twist P S}

lemma Wrap.mono (h : t.Wrap I d) (hij : I ⊆ J) : t.Wrap J d := by
  obtain ⟨σ,p,w⟩ := h
  exact ⟨σ,p,fun i hi => w i (mt (@hij i) hi)⟩

lemma Wrap.of_le (h : t.Wrap I d) (hs : d'.2 = d.2) (w : ∀ i ∉ I, t.w d i ≤ t.w d' i) :
    t.Wrap I d' := by
  obtain ⟨σ,p,w'⟩ := h
  exact ⟨σ, hs.symm ▸ p, fun i hi => (w' i hi).trans (w i hi)⟩

lemma Wrap.hot (h : t.Wrap I d) : t.Hot Iᶜ d := by
  obtain ⟨σ,p,w⟩ := h
  exact ⟨σ,p.subset (Set.subset_univ _),w⟩

@[simp] lemma wrap_empty : t.Wrap ∅ d ↔ t.Wide d := by simp [Wrap, Wide, Hot]

lemma Wrap.of_wide (h : t.Wide d) : t.Wrap I d :=
  (wrap_empty.mpr h).mono (Set.empty_subset I)

lemma Wrap.mark (h : t.Wrap I d) {i} (hi : i ∈ I) (p : P) :
    t.Wrap I (d + mark i p) := by
  refine h.of_le (by simp) ?_
  intro k hk
  simp [w_add, ne_of_mem_of_not_mem hi hk]

lemma Wrap.sub_mark (h : t.Wrap I d) {i} (hi : i ∈ I) (p : P) :
    t.Wrap I (d - Studio.mark i p) := by simpa only [map_neg, ← sub_eq_add_neg] using h.mark hi (-p)

lemma Wrap.stitch [Lattice P] (h : t.Wrap I d) (ok : t.OK)
    {r : Pair} (hi : r.i ∈ I) (hj : r.j ∈ I) (s : S) :
    t.Wrap I (d + stitch r s) := by
  obtain ⟨σ,p,w⟩ := h
  obtain ⟨b,hb,hb'⟩ := ok.cover (d.2 r + s)
  refine ⟨σ + Finsupp.single r (b - σ r), ⟨?_,?_⟩, ?_⟩
  · intro r'
    obtain rfl|hne := eq_or_ne r r'
    · simpa using hb
    · simpa [hne] using p.1 r'
  · intro r' hr
    obtain rfl|hne := eq_or_ne r r'
    · simpa using hb'
    · simpa [hne] using p.2 r' hr
  intro k hk
  simpa [due, w_add, ne_of_mem_of_not_mem hi hk, ne_of_mem_of_not_mem hj hk] using w k hk

lemma Wrap.seam [Lattice P] (h : t.Wrap I d) (ok : t.OK)
    {i j} (hi : i ∈ I) (hj : j ∈ I) (s : S) :
    t.Wrap I (d + seam i j s) := by
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · rw [seam_of_lt hlt]; exact h.stitch ok hi hj s
  · simpa using h
  · rw [seam_of_gt hgt]; exact h.stitch ok hj hi _

lemma Wrap.sub_seam [Lattice P] (h : t.Wrap I d) (ok : t.OK)
    {i j} (hi : i ∈ I) (hj : j ∈ I) (s : S) :
    t.Wrap I (d - Studio.seam i j s) := by
  simpa only [map_neg, ← sub_eq_add_neg] using h.seam ok hi hj (-s)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed
