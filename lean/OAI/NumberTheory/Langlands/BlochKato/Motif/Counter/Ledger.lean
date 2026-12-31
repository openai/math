module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSizeFinite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Rank bookkeeping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet

variable {S : Space} {ι : Type} [Fintype ι]

/-- Increasing deficiency (also with an initial term). -/
lemma shortfall (I : Ivl S) {x y : Cut S} {L C : ι → Cut S}
    (h : x ≤ y) (g : ∀ i, L i ≤ C i) :
    I.size x + (∑ i, I.size (L i)) - I.size (x ⊔ Finset.univ.sup L) ≤
    I.size y + (∑ i, I.size (C i)) - I.size (y ⊔ Finset.univ.sup C) := by
  have d (x y) (h : x ≤ y) : y.gap x = I.size y - I.size x := by
    rw [I.gap_eq_size_sub_size, inf_of_le_right h]
  have z := (Cut.gap_sup y x (Finset.univ.sup C) (Finset.univ.sup L)).trans
    (add_le_add le_rfl (Cut.gap_finset_sup _ C L))
  rw [d _ _ h, d _ _ (sup_le_sup h (Finset.sup_mono_fun fun i _ => g i)),
    Finset.sum_congr rfl (fun i _ => d _ _ (g i)), Finset.sum_sub_distrib] at z
  linarith

lemma full_size (I : Ivl S) {x y : Cut S} {L C : ι → Cut S}
    (hx : I.lo ≤ x) (hl : ∀ i, I.lo ≤ L i)
    (h : x ≤ y) (g : ∀ i, L i ≤ C i)
    (e : I.size (y ⊔ Finset.univ.sup C) ≥ I.size y + ∑ i, I.size (C i)) :
    I.size (x ⊔ Finset.univ.sup L) = I.size x + ∑ i, I.size (L i) := by
  have z := shortfall I hx hl
  rw [sup_eq_left.mpr (Finset.sup_le (fun _ _ => le_rfl))] at z
  simp only [I.size_lo, Finset.sum_const_zero] at z
  linarith [shortfall I h g]

lemma full_rank {L C : ι → Cut S}
    (g : ∀ i, L i ≤ C i)
    (e : (Finset.univ.sup C).rk = ∑ i, (C i).rk) :
    (Finset.univ.sup L).rk = ∑ i, (L i).rk := by
  have h := Cut.gap_finset_sup Finset.univ C L
  rw [Cut.gap_of_ge (Finset.sup_mono_fun fun i _ => g i),
    Finset.sum_congr rfl (fun i _ => Cut.gap_of_ge (g i)), Finset.sum_sub_distrib] at h
  exact le_antisymm (Cut.rk_finset_sup_le ..) (by linarith)

/-- Lower estimate with each cap shrunk. -/
lemma pin_below (I : Ivl S) {b x : Cut S} {L C : ι → Cut S}
    (h : ∀ i, L i ≤ C i) (hb : b ≤ x) (hl : ∀ i, L i ≤ x) :
    (∑ i, I.size (L i)) - (∑ i, I.size (C i)) + I.size (b ⊔ Finset.univ.sup C) ≤
      I.size x := by
  have e : b ⊔ Finset.univ.sup L ≤ x :=
    sup_le hb (Finset.sup_le fun i _ => hl i)
  linarith [I.size_mono e, shortfall I (le_refl b) h]

/-- Dual upper estimate by paying for adding caps back one at a time. -/
lemma pin_above (I : Ivl S) {b x t : Cut S} {C w : ι → Cut S}
    (hb : b ≤ x) (hx : x ≤ t) (hc : ∀ i, C i ≤ t)
    (hw : ∀ i, x ≤ w i) (rest : ∀ i j, j ≠ i → C j ≤ w i) :
    I.size x ≤ I.size t + ∑ i, (I.size (w i) - I.size (b ⊔ Finset.univ.sup C)) := by
  classical
  let u := b ⊔ Finset.univ.sup C
  have aux (s : Finset ι) :
      I.size x ≤ I.size (x ⊔ s.sup C) + ∑ i ∈ s, (I.size (w i) - I.size u) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi, sup_left_comm, I.size_sup]
      have d : x ⊔ s.sup C ≤ w i := sup_le (hw i)
        (Finset.sup_le fun j hj => rest i j (by rintro rfl; exact hi hj))
      have e : u ≤ C i ⊔ w i := by
        refine sup_le ((hb.trans (hw i)).trans le_sup_right) (Finset.sup_le fun j _ => ?_)
        by_cases h : j = i
        · rw [h]; exact le_sup_left
        · exact (rest i j h).trans le_sup_right
      have z := I.size_mono e
      rw [I.size_sup (C i)] at z
      linarith [Cut.gap_anti_right d (C i)]
  exact (aux _).trans (add_le_add
    (I.size_mono (sup_le hx (Finset.sup_le fun i _ => hc i))) le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
