module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Certified

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table

open BSD.P2
open Filter

variable {P : Pencil} {a : ℚ} {I : Type} (T : Table P a I) [Fintype I]

/-- Admissibility at mask cost `c`. -/
structure Admissible (c : Pole) : Prop where
  pos : 0 < a
  dep_pos (i : I) : 0 < T.dep i
  total : ∑ i, T.dep i = (a : ℝ)
  certified : T.Certified
  nonneg : 0 ≤ c
  pin : c.IsPin
  full (x : AbsPlace) : T.FullLocal x.abs (c (.inl x))

variable {T} {c : Pole}

lemma Admissible.mono (h : T.Admissible c) {c' : Pole} (hc' : c ≤ c')
    (hp : c'.IsPin) : T.Admissible c' :=
  { h with
    nonneg := h.nonneg.trans hc'
    pin := hp
    full := fun x => (h.full x).mono (hc' (.inl x)) }

lemma Admissible.toFull (h : T.Admissible c) : T.Full :=
  ⟨h.pos,h.dep_pos,h.total⟩

lemma Full.dep_le (h : T.Full) (i : I) : T.dep i ≤ (a : ℝ) := by
  rw [← h.total]
  exact Finset.single_le_sum (fun j _ => (h.dep_pos j).le) (Finset.mem_univ i)

lemma Full.nonempty (h : T.Full) : Nonempty I := by
  by_contra! hx
  have hsum := h.total
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact (show (0 : ℝ) < a by exact_mod_cast h.pos).ne hsum

lemma Admissible.dep_le (h : T.Admissible c) (i : I) : T.dep i ≤ (a : ℝ) := h.toFull.dep_le i

lemma Admissible.nonempty (h : T.Admissible c) : Nonempty I := h.toFull.nonempty

lemma Admissible.affordable (h : T.Admissible c) (x : AbsPlace) (S : Set I) :
    T.Affordable x.abs S (c (.inl x)) :=
  (h.full x).affordable S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
