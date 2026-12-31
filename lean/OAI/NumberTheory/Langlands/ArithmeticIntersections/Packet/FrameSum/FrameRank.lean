module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameZip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameFold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSizeFinite

/-!
# Rank computations for frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace FrameSum

open Pt Cut
open Finset hiding Nonempty
variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}
variable {κ : Type} {F F' F'' : FrameSum S κ}
    {I I' I'' : Ivl S} {J J' J'' : κ → Ivl S}
    {X Y R T : κ → Cut S} {A B : Cut S}
    {x y : Pt S} {u v : κ → Pt S}

section Mk
variable [IsOrderedAddMonoid G] [Fintype κ] {c f : κ → Cut S}

theorem size_merge_le (hc : ∀ i, (c i).Hom (J i) I) (hf : ∀ i, (f i).Hom (J i) I') :
    (I.prod I').size (merge c f) ≤ ∑ i, (J i).rk :=
  calc
    _ ≤ ∑ i, (I.prod I').size ((c i).rev ≫ₖ f i) :=
      Ivl.size_univ_sup_le fun i => (hc i).rel.rev.seq (hf i).rel
    _ ≤ _ := sum_le_sum fun i _ => (hc i).size_span_le (hf i)

theorem rk_le_of_gen (hc : ∀ i, (c i).Hom (J i) I)
    (gen : (univ.sup fun i => (c i).ran) = I.hi) :
    I.rk ≤ ∑ i, (J i).rk := by
  rw [← I.size_hi, ← gen]
  refine (Ivl.size_univ_sup_le (fun i => (hc i).rel.has_ran)).trans (sum_le_sum fun i _ => ?_)
  rw [← (hc i).rank_nullity]
  exact le_add_of_nonneg_left (hc i).rel.has_ker.size_nonneg

/-- Biproduct criterion: generating maps and rank lower bound suffice. -/
theorem good_ofInc [Nonempty κ] (hc : ∀ i, (c i).Hom (J i) I)
    (gen : (univ.sup fun i => (c i).ran) = I.hi)
    (rk : (∑ i, (J i).rk) ≤ I.rk) :
    (ofInc J c).Good I J := by
  refine good_ofInc_of_merge hc gen fun j => ?_
  have hf := fun i => hom_delta J i j
  exact (rel_merge hc (fun i => (hf i).rel)).hom_of_size
    ((dom_merge hc hf).trans gen) ((size_merge_le hc hf).trans rk)

end Mk

namespace Good

variable [Fintype κ] [Nonempty κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h

theorem size_zip (hx : ∀ i, (J i).Has (X i)) :
    I.size (F.zip X) = ∑ i, (J i).size (X i) := by
  classical
  let Z (s : Finset κ) (i) := if i ∈ s then X i else (J i).lo
  have hz (s) (i) : (J i).Has (Z s i) := by
    unfold Z; split
    · exact hx i
    · exact (J i).has_lo
  suffices ∀ s, I.size (F.zip (Z s)) = ∑ i ∈ s, (J i).size (X i) by
    simpa [show Z univ = X from funext fun i => ite_eq_left (mem_univ i)] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show Z ∅ = (fun i => (J i).lo) from funext fun i => ite_eq_right (notMem_empty i),
      h.zip_lo, I.size_lo, sum_empty]
  | insert i s hi ih =>

    have supj : (fun j => Z {i} j ⊔ Z s j) = Z (insert i s) := by
      funext j
      by_cases e : j = i
      · subst j; simpa [Z, hi] using (hx i).1
      · simpa [Z, e] using (hz s j).1
    have infj : (fun j => Z {i} j ⊓ Z s j) = (fun j => (J j).lo) := by
      funext j
      by_cases e : j = i
      · subst j; simpa [Z, hi] using (hx i).1
      · simpa [Z, e] using (hz s j).1
    have coord : I.size (F.zip (Z {i})) = (J i).size (X i) := by
      rw [h.zip_single (i := i) (fun j e => ite_eq_right (by simpa)),
        (h.inc_hom i).size_image_of_mono (h.ker_inc i) (hz {i} i)]
      simp [Z]
    rw [sum_insert hi, ← ih, ← coord, ← I.size_sup_add_size_inf,
      h.sup_zip (hz {i}), h.inf_zip (hz {i}) (hz s), supj, infj, h.zip_lo, I.size_lo, add_zero]

theorem rk_eq : I.rk = ∑ i, (J i).rk := by
  simpa only [h.zip_hi, Ivl.size_hi] using h.size_zip fun i => (J i).has_hi

theorem gap_zip (hx : ∀ i, (J i).Has (X i)) (hy : ∀ i, (J i).Has (Y i)) :
    (F.zip X).gap (F.zip Y) = ∑ i, (X i).gap (Y i) := by
  rw [I.gap_eq_size_sub_size, h.inf_zip hx hy, h.size_zip hx,
    h.size_zip (fun i => (hx i).inf (hy i)), ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => ((J i).gap_eq_size_sub_size ..).symm

include h'

theorem size_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (I.prod I').size (F.zipRel F' R) = ∑ i, ((J i).prod (J' i)).size (R i) := by
  rw [← Ivl.size_mulVal_add_size_dom, h.mulVal_zipRel h' hr, h.dom_zipRel h' hr,
    h'.size_zip (fun i => (hr i).has_mulVal), h.size_zip (fun i => (hr i).has_dom),
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Ivl.size_mulVal_add_size_dom ..

theorem gap_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    (F.zipRel F' R).gap (F.zipRel F' T) = ∑ i, (R i).gap (T i) := by
  rw [(I.prod I').gap_eq_size_sub_size, h.inf_zipRel h' hr ht, h.size_zipRel h' hr,
    h.size_zipRel h' (fun i => (hr i).inf (ht i)), ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (((J i).prod (J' i)).gap_eq_size_sub_size ..).symm

end Good
end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
