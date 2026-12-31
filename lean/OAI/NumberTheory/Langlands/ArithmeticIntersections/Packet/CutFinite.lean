module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom

/-!
# Finite sums of cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
variable {S : PP Mat} {I J K : Ivl S} {R T X Y : Cut S}
open Finset
variable {κ : Type*}

theorem Pt.sum_pair (s : Finset κ) (x y : κ → Pt S) :
    ∑ i ∈ s, pair (x i) (y i) = pair (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, ih, pair_add_pair, sum_insert ha, sum_insert ha]

namespace Cut
variable {s : Finset κ} {U : κ → Cut S} {u v : κ → Pt S} {x y : Pt S}

theorem sum_mem (h : ∀ i ∈ s, u i ∈ X) : ∑ i ∈ s, u i ∈ X :=
  sum_induction _ (· ∈ X) (fun _ _ => add_mem) X.zero_mem h

theorem pair_sum_mem (h : ∀ i ∈ s, pair (u i) (v i) ∈ X) :
    pair (∑ i ∈ s, u i) (∑ i ∈ s, v i) ∈ X := by
  rw [← Pt.sum_pair]
  exact sum_mem h

theorem sum_mem_finset_sup (h : ∀ i ∈ s, u i ∈ U i) :
    ∑ i ∈ s, u i ∈ s.sup U :=
  sum_mem fun i hi => Finset.le_sup (f := U) hi (h i hi)

theorem pair_sum_mem_finset_sup (h : ∀ i ∈ s, pair (u i) (v i) ∈ U i) :
    pair (∑ i ∈ s, u i) (∑ i ∈ s, v i) ∈ s.sup U := by
  rw [← Pt.sum_pair]
  exact sum_mem_finset_sup h

theorem mem_finset_sup : x ∈ s.sup U ↔
    ∃ u : κ → Pt S, (∀ i ∈ s, u i ∈ U i) ∧ ∑ i ∈ s, u i = x := by
  classical
  constructor
  · induction s using Finset.induction_on generalizing x with
    | empty =>
      rw [sup_empty, mem_bot]
      rintro rfl; exact ⟨0, by simp⟩
    | insert i s hi ih =>
      rw [sup_insert]
      rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := ih hz
      have n {j} (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      refine ⟨fun j => if j = i then y else u j, ?_, ?_⟩
      · intro j hj
        dsimp only
        rcases mem_insert.mp hj with rfl | hj
        · rwa [ite_eq_left rfl]
        · rw [ite_eq_right (n hj)]; exact hu j hj
      · rw [sum_insert hi, ite_eq_left rfl, sum_congr rfl (show ∀ j ∈ s, (if j = i then y else u j) = u j
          from fun j hj => ite_eq_right (n hj))]
  · rintro ⟨u, hu, rfl⟩; exact sum_mem_finset_sup hu

theorem mem_univ_sup [Fintype κ] : x ∈ univ.sup U ↔
    ∃ u : κ → Pt S, (∀ i, u i ∈ U i) ∧ ∑ i, u i = x := by simp [mem_finset_sup]

theorem pair_mem_univ_sup [Fintype κ] : pair x y ∈ univ.sup U ↔
    ∃ u v : κ → Pt S, (∀ i, pair (u i) (v i) ∈ U i) ∧ ∑ i, u i = x ∧ ∑ i, v i = y := by
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := mem_univ_sup.mp h
    refine ⟨fun i => (w i).fst, fun i => (w i).snd, by simpa only [pair_eta], ?_⟩
    rw [← pair_inj, ← sum_pair]; simpa only [pair_eta]
  · rintro ⟨u, v, h, rfl, rfl⟩; exact pair_sum_mem_finset_sup fun i _ => h i

end Cut

variable {s : Finset κ} {U : κ → Cut S}

theorem mapFinsetSup {α β : Type*}
    [SemilatticeSup α] [OrderBot α] [SemilatticeSup β] [OrderBot β]
    (hs : s.Nonempty) (f : α → β) (u : κ → α)
    (h : ∀ i ∈ s, ∀ x, f (u i ⊔ x) = f (u i) ⊔ f x) :
    f (s.sup u) = s.sup fun i => f (u i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s hi _ ih =>
    rw [sup_cons, sup_cons, h _ (mem_cons_self ..), ih fun j hj => h _ (mem_cons_of_mem hj)]

theorem Ivl.has_finset_sup (hs : s.Nonempty) (h : ∀ i ∈ s, I.Has (U i)) :
    I.Has (s.sup U) := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨(h i hi).1.trans (Finset.le_sup hi), Finset.sup_le fun j hj => (h j hj).2⟩

theorem Ivl.has_univ_sup [Fintype κ] [_root_.Nonempty κ] (h : ∀ i, I.Has (U i)) :
    I.Has (univ.sup U) :=
  Ivl.has_finset_sup univ_nonempty fun i _ => h i

namespace Cut

theorem rel_univ_sup [Fintype κ] [_root_.Nonempty κ] (h : ∀ i, (U i).Rel I J) :
    (univ.sup U).Rel I J :=
  Ivl.has_univ_sup h

theorem rev_finset_sup (s : Finset κ) (U : κ → Cut S) :
    (s.sup U).rev = s.sup fun i => (U i).rev :=
  map_finset_sup revIso s U

theorem dom_finset_sup (s : Finset κ) (U : κ → Cut S) :
    (s.sup U).dom = s.sup fun i => (U i).dom := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sup_cons, sup_cons, dom_sup, ih]

theorem ran_finset_sup (s : Finset κ) (U : κ → Cut S) :
    (s.sup U).ran = s.sup fun i => (U i).ran := by
  simp only [← dom_rev, rev_finset_sup, dom_finset_sup]

theorem prod_finset_sup (s : Finset κ) (U V : κ → Cut S) :
    (s.sup U).prod (s.sup V) = s.sup fun i => (U i).prod (V i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sup_cons, sup_cons, sup_cons, ← ih, prod_sup_prod]

theorem image_finset_sup (hs : s.Nonempty) (h : ∀ i ∈ s, U i ≤ R.dom) :
    R.image (s.sup U) = s.sup fun i => R.image (U i) :=
  mapFinsetSup hs R.image U fun i hi => image_sup (h i hi)

theorem finset_sup_seq (hs : s.Nonempty) (h : ∀ i ∈ s, (U i).ran ≤ R.dom) :
    s.sup U ≫ₖ R = s.sup fun i => U i ≫ₖ R :=
  mapFinsetSup hs (· ≫ₖ R) U fun i hi => sup_seq (h i hi)

theorem seq_finset_sup (hs : s.Nonempty) (h : ∀ i ∈ s, (U i).dom ≤ R.ran) :
    R ≫ₖ s.sup U = s.sup fun i => R ≫ₖ U i :=
  mapFinsetSup hs (R ≫ₖ ·) U fun i hi => seq_sup (h i hi)

variable [Fintype κ] [_root_.Nonempty κ]

theorem Hom.image_univ_sup (h : R.Hom I J) (hu : ∀ i, I.Has (U i)) :
    R.image (univ.sup U) = univ.sup fun i => R.image (U i) :=
  image_finset_sup univ_nonempty fun i _ => (hu i).2.trans h.dom.ge

theorem Hom.univ_sup_seq (h : R.Hom I J) (hu : ∀ i, (U i).Rel K I) :
    univ.sup U ≫ₖ R = univ.sup fun i => U i ≫ₖ R :=
  finset_sup_seq univ_nonempty fun i _ => (hu i).ran_le.trans h.dom.ge

theorem ident_of_gen {L : κ → Ivl S} (hu : ∀ i, (U i).Hom (L i) I)
    (gen : (univ.sup fun i => (U i).ran) = I.hi) :
    (univ.sup fun i => (U i).rev ≫ₖ U i) = I.ident := by
  apply eq_of_dom_mulVal
  · refine Finset.sup_le fun i _ => le_pair.mpr ?_
    rintro x y ⟨z, hx, hy⟩
    exact ⟨(hu i).rel.ran_le ⟨z, hx⟩, (hu i).sub_mem hx hy⟩
  · rw [I.dom_ident, dom_finset_sup]
    simp only [show ∀ i, ((U i).rev ≫ₖ U i).dom = (U i).rev.dom from fun i =>
      (hu i).dom_seq (hu i).rel.rev, dom_rev]
    exact gen.ge

  · rw [I.mulVal_ident]
    exact (rel_univ_sup fun i => (hu i).rel.rev.seq (hu i).rel).lo_le_mulVal

/-- Summing extensions along a generating family recovers the original hom.
Each summand is its restriction (as graph) to one range. -/
theorem Hom.univ_sup_induced (h : R.Hom I J) {L : κ → Ivl S}
    (hu : ∀ i, (U i).Hom (L i) I)
    (gen : (univ.sup fun i => (U i).ran) = I.hi) :
    (univ.sup fun i => (U i).rev ≫ₖ U i ≫ₖ R) = R := by
  simp only [← seq_assoc]
  rw [← h.univ_sup_seq (fun i => (hu i).rel.rev.seq (hu i).rel),
    ident_of_gen hu gen, h.rel.ident_seq]

theorem Hom.eq_of_gen (h : R.Hom I J) (k : T.Hom I J) {L : κ → Ivl S}
    (hu : ∀ i, (U i).Hom (L i) I)
    (gen : (univ.sup fun i => (U i).ran) = I.hi)
    (e : ∀ i, U i ≫ₖ R = U i ≫ₖ T) : R = T := by
  rw [← h.univ_sup_induced hu gen, ← k.univ_sup_induced hu gen]
  simp only [e]

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
