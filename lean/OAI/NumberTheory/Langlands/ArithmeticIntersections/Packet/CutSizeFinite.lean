module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutFinite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Further size calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}
variable {R R' T T' X Y : Cut S} {I J : Ivl S}
open Finset hiding Nonempty
variable {K : Ivl S} {κ : Type*}

namespace Cut.Hom

variable (h : R.Hom I J)
include h

theorem size_span (k : T.Hom I K) :
    (J.prod K).size (R.rev ≫ₖ T) = I.rk - I.size (R.ker ⊓ T.ker) := by
  rw [← Ivl.size_mulVal_add_size_dom, k.dom_seq h.rel.rev, dom_rev, Cut.mulVal_seq,
    mulVal_rev, k.size_image h.rel.has_ker, sub_add_eq_add_sub, h.rank_nullity]

theorem size_span_le [IsOrderedAddMonoid G] (k : T.Hom I K) :
    (J.prod K).size (R.rev ≫ₖ T) ≤ I.rk := by
  rw [h.size_span k]
  exact sub_le_self _ (h.rel.has_ker.inf k.rel.has_ker).size_nonneg

end Cut.Hom

variable [IsOrderedAddMonoid G]

theorem Cut.Rel.hom_of_size (h : R.Rel I J) (d : R.dom = I.hi)
    (k : (I.prod J).size R ≤ I.rk) : R.Hom I J := by
  refine ⟨h, d, h.has_mulVal.size_eq_zero.mp (le_antisymm ?_ h.has_mulVal.size_nonneg)⟩
  rw [← Ivl.size_mulVal_add_size_dom, d, I.size_hi] at k
  exact add_le_iff_nonpos_left.mp k

namespace Ivl

theorem Has.size_sup_le (h : I.Has X) (k : I.Has Y) :
    I.size (X ⊔ Y) ≤ I.size X + I.size Y := by
  rw [← size_sup_add_size_inf]
  exact le_add_of_nonneg_right (h.inf k).size_nonneg

theorem size_finset_sup_le {s : Finset κ} {U : κ → Cut S}
    (h : ∀ i ∈ s, I.Has (U i)) :
    I.size (s.sup U) ≤ ∑ i ∈ s, I.size (U i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using I.size_mono (bot_le (a := I.lo))
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons i s hi hs ih =>
      rw [sup_cons, sum_cons]
      have g : ∀ j ∈ s, I.Has (U j) := fun j hj => h _ (mem_cons_of_mem hj)
      exact ((h _ (mem_cons_self ..)).size_sup_le (has_finset_sup hs g)).trans
        (add_le_add le_rfl (ih g))

theorem size_univ_sup_le [Fintype κ] {U : κ → Cut S} (h : ∀ i, I.Has (U i)) :
    I.size (univ.sup U) ≤ ∑ i, I.size (U i) :=
  size_finset_sup_le fun i _ => h i

end Ivl

namespace Cut

theorem rk_finset_sup_le (s : Finset κ) (U : κ → Cut S) :
    (s.sup U).rk ≤ ∑ i ∈ s, (U i).rk := by
  have h : ∀ i ∈ s, (s.sup U).ivl.Has (U i) :=
    fun i hi => ⟨bot_le, Finset.le_sup hi⟩
  simpa only [Ivl.size_ivl] using Ivl.size_finset_sup_le h

protected theorem gap_finset_sup (s : Finset κ) (U V : κ → Cut S) :
    (s.sup U).gap (s.sup V) ≤ ∑ i ∈ s, (U i).gap (V i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sup_cons, sup_cons, sum_cons]
    exact (Cut.gap_sup ..).trans (add_le_add le_rfl ih)

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
