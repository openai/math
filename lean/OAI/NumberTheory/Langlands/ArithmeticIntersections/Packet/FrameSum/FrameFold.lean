module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCoord

/-!
# Universal property of biproduct frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace FrameSum

open Pt Cut
open Finset hiding Nonempty
variable {S : PP Mat}
variable {κ : Type} {F F' F'' : FrameSum S κ}
    {I I' I'' : Ivl S} {J J' J'' : κ → Ivl S}
    {X Y R T : κ → Cut S} {A B : Cut S}
    {x y : Pt S} {u v : κ → Pt S}

/-- Combine graphs along a family of maps. -/
def merge [Fintype κ] (c f : κ → Cut S) : Cut S :=
  univ.sup fun i => (c i).rev ≫ₖ f i

/-- Combine maps (or relations) into a map out of the sum. -/
def fold [Fintype κ] (F : FrameSum S κ) (f : κ → Cut S) : Cut S :=
  merge F.inc f

open scoped Classical in
/-- Matrix of Kronecker deltas. -/
def delta (J : κ → Ivl S) (i j : κ) : Cut S :=
  if i = j then (J i).ident else (J i).zero (J j)

@[simp] theorem delta_self (J : κ → Ivl S) (i) : delta J i i = (J i).ident := by simp [delta]

theorem delta_ne (J : κ → Ivl S) {i j} (e : i ≠ j) :
    delta J i j = (J i).zero (J j) :=
  ite_eq_right e

theorem hom_delta (J : κ → Ivl S) (i j) : (delta J i j).Hom (J i) (J j) := by
  by_cases e : i = j
  · subst j; rw [delta_self]; exact (J i).hom_ident
  · rw [delta_ne _ e]; exact (J i).hom_zero _

/-- Biproduct frame from generating maps satisfying directness. -/
def ofInc [Fintype κ] (J : κ → Ivl S) (c : κ → Cut S) : FrameSum S κ where
  inc := c
  proj j := merge c fun i => delta J i j

section Merge

variable [Fintype κ] {c f : κ → Cut S}
variable (hc : ∀ i, (c i).Hom (J i) I)
include hc

theorem rel_merge [Nonempty κ] (hf : ∀ i, (f i).Rel (J i) I') :
    (merge c f).Rel I I' :=
  rel_univ_sup fun i => (hc i).rel.rev.seq (hf i)

theorem dom_merge (hf : ∀ i, (f i).Hom (J i) I') :
    (merge c f).dom = univ.sup fun i => (c i).ran := by
  unfold merge
  rw [dom_finset_sup]
  congr 1
  funext i
  rw [(hf i).dom_seq (hc i).rel.rev, dom_rev]

theorem ran_merge (hf : ∀ i, (f i).Rel (J i) I') :
    (merge c f).ran = univ.sup fun i => (f i).ran := by
  unfold merge
  rw [ran_finset_sup]
  congr 1
  funext i
  rw [ran_seq, ran_rev, (hc i).dom, (hf i).image_hi]

theorem seq_merge (hf : ∀ i, (f i).Hom (J i) I') (hm : (merge c f).Hom I I') (i) :
    c i ≫ₖ merge c f = f i := by
  have le : (c i).rev ≫ₖ f i ≤ merge c f :=
    Finset.le_sup (f := fun i => (c i).rev ≫ₖ f i) (mem_univ i)
  refine ((hf i).eq_of_le ((hc i).seq hm) (le_pair.mpr ?_)).symm
  intro x y e
  obtain ⟨s, hs⟩ := (hc i).exists_output ((hf i).rel.dom_le (mem_dom_of e))
  exact ⟨s, hs, le ⟨_, hs, e⟩⟩

theorem good_ofInc_of_merge
    (gen : (univ.sup fun i => (c i).ran) = I.hi)
    (hm : ∀ j, (merge c (fun i => delta J i j)).Hom I (J j)) :
    (ofInc J c).Good I J where
  inc_hom := hc
  proj_hom := hm
  inc_proj i := (seq_merge hc (fun k => hom_delta J k i) (hm i) i).trans (delta_self _ _)
  inc_proj_ne {i j} e :=
    (seq_merge hc (fun k => hom_delta J k j) (hm j) i).trans (delta_ne _ e)
  full := gen

end Merge

namespace Good

variable [Fintype κ] [Nonempty κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h

theorem rel_fold (hr : ∀ i, (R i).Rel (J i) I') : (F.fold R).Rel I I' :=
  rel_merge h.inc_hom hr

omit [Nonempty κ] in
theorem dom_fold (hr : ∀ i, (R i).Hom (J i) I') : (F.fold R).dom = I.hi :=
  (dom_merge h.inc_hom hr).trans h.full

omit [Nonempty κ] in
theorem ran_fold (hr : ∀ i, (R i).Rel (J i) I') :
    (F.fold R).ran = univ.sup fun i => (R i).ran :=
  ran_merge h.inc_hom hr

theorem mem_fold (hr : ∀ i, (R i).Rel (J i) I') (a : F.Coord x u) :
    pair x y ∈ F.fold R ↔ ∃ v : κ → Pt S, (∀ i, pair (u i) (v i) ∈ R i) ∧ ∑ i, v i = y := by
  unfold fold merge
  rw [pair_mem_univ_sup]
  simp only [pair_mem_seq, pair_mem_rev]

  constructor
  · rintro ⟨s, t, e, rfl, rfl⟩
    choose v hv ev using e
    exact ⟨t, fun i =>
      of_sub_mem_ker (ev i) ((hr i).lo_le_ker (h.coord_unique a (h.coord_sum hv) i)), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨s, hs, e⟩ := h.coord_decomp a
    exact ⟨s, v, fun i => ⟨_, hs i, hv i⟩, e, rfl⟩

theorem mulVal_fold (hr : ∀ i, (R i).Rel (J i) I') :
    (F.fold R).mulVal = univ.sup fun i => (R i).mulVal := by
  refine Cut.ext fun y => ?_
  rw [mem_mulVal, h.mem_fold hr F.coord_zero, mem_univ_sup]
  exact Iff.rfl

theorem hom_fold (hr : ∀ i, (R i).Hom (J i) I') : (F.fold R).Hom I I' where
  rel := h.rel_fold fun i => (hr i).rel
  dom := h.dom_fold hr
  mulVal := by
    rw [h.mulVal_fold fun i => (hr i).rel]
    simp only [show ∀ i, (R i).mulVal = I'.lo from fun i => (hr i).mulVal]
    exact sup_const univ_nonempty _

theorem inc_fold (hr : ∀ i, (R i).Hom (J i) I') (i) :
    F.inc i ≫ₖ F.fold R = R i :=
  seq_merge h.inc_hom hr (h.hom_fold hr) i

theorem fold_eq (ha : A.Hom I I') : F.fold (fun i => F.inc i ≫ₖ A) = A :=
  ha.univ_sup_induced h.inc_hom h.full

theorem hom_ext (ha : A.Hom I I') (hb : B.Hom I I')
    (e : ∀ i, F.inc i ≫ₖ A = F.inc i ≫ₖ B) : A = B :=
  ha.eq_of_gen hb h.inc_hom h.full e

omit [Nonempty κ] in
theorem inc_proj_delta (i j) : F.inc i ≫ₖ F.proj j = delta J i j := by
  by_cases e : i = j
  · subst j; rw [h.inc_proj, delta_self]
  · rw [h.inc_proj_ne e, delta_ne _ e]

theorem fold_delta (j) : F.fold (fun i => delta J i j) = F.proj j := by
  simp only [← h.inc_proj_delta]
  exact h.fold_eq (h.proj_hom j)

theorem ofInc_inc : ofInc J F.inc = F :=
  FrameSum.ext rfl (funext h.fold_delta)

theorem eq_of_inc (k : F'.Good I J) (e : ∀ i, F.inc i = F'.inc i) : F = F' := by
  rw [← h.ofInc_inc, funext e, k.ofInc_inc]

end Good

theorem zipRel_eq_fold [Fintype κ] (F F' : FrameSum S κ) (R) :
    F.zipRel F' R = F.fold (fun i => R i ≫ₖ F'.inc i) := by
  simp only [zipRel, seq_assoc, fold, merge]

end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
