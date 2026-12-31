module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCoord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAdd

/-!
# Algebra of finite direct sums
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

namespace Good

variable [Fintype κ] [Nonempty κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h

/-! ## Subobjects -/

theorem image_proj_zip (hx : ∀ i, (J i).Has (X i)) (i) :
    (F.proj i).image (F.zip X) = X i := by
  unfold zip
  rw [(h.proj_hom i).image_univ_sup fun j => (h.inc_hom j).rel.has_image _]
  simp only [← image_seq]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases e : j = i
    · subst j; rw [h.inc_proj, (hx i).image_ident]
    · rw [h.inc_proj_ne e, Ivl.image_zero]; exact (hx i).1
  · refine le_trans ?_ (Finset.le_sup (mem_univ i))
    rw [h.inc_proj, (hx i).image_ident]

theorem zip_le_zip (hx : ∀ i, (J i).Has (X i)) (hy : ∀ i, (J i).Has (Y i)) :
    F.zip X ≤ F.zip Y ↔ ∀ i, X i ≤ Y i := by
  refine ⟨fun e i => ?_, F.zip_mono⟩
  rw [← h.image_proj_zip hx, ← h.image_proj_zip hy]
  exact image_mono_right e

theorem zip_inj (hx : ∀ i, (J i).Has (X i)) (hy : ∀ i, (J i).Has (Y i)) :
    F.zip X = F.zip Y ↔ ∀ i, X i = Y i := by
  rw [le_antisymm_iff, h.zip_le_zip hx hy, h.zip_le_zip hy hx, ← forall_and]
  simp only [← le_antisymm_iff]

omit [Nonempty κ] in
theorem sup_zip (hx : ∀ i, (J i).Has (X i)) (Y) :
    F.zip X ⊔ F.zip Y = F.zip (fun i => X i ⊔ Y i) := by
  refine le_antisymm (_root_.sup_le (F.zip_mono fun _ => le_sup_left)
    (F.zip_mono fun _ => le_sup_right)) ?_
  refine Finset.sup_le fun i _ => ?_
  rw [(h.inc_hom i).image_sup (hx i)]
  exact sup_le_sup (F.le_zip X i) (F.le_zip Y i)

theorem inf_zip (hx : ∀ i, (J i).Has (X i)) (hy : ∀ i, (J i).Has (Y i)) :
    F.zip X ⊓ F.zip Y = F.zip (fun i => X i ⊓ Y i) := by
  refine h.ext_sub ((h.has_zip _).inf (h.has_zip _)) (h.has_zip _) fun x u a => ?_
  rw [Cut.mem_inf, h.mem_zip hx a, h.mem_zip hy a, ← forall_and,
    h.mem_zip (fun i => (hx i).inf (hy i)) a]
  exact Iff.rfl

omit [Nonempty κ] in
theorem zip_single {i} (hy : ∀ j, j ≠ i → X j = (J j).lo) :
    F.zip X = (F.inc i).image (X i) := by
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (F.le_zip _ _)
  by_cases e : j = i
  · exact le_of_eq (by rw [e])
  · rw [hy _ e, (h.inc_hom j).image_lo]
    exact ((h.inc_hom i).rel.has_image _).1

/-! ## Relations -/

theorem zipRel_ident :
    F.zipRel F (fun i => (J i).ident) = I.ident := by
  unfold zipRel
  simp only [seq_assoc, show ∀ i, (J i).ident ≫ₖ F.inc i = F.inc i
    from fun i => (h.inc_hom i).rel.ident_seq]
  exact ident_of_gen h.inc_hom h.full

end Good

theorem le_zipRel [Fintype κ] (F F' : FrameSum S κ) (R : κ → Cut S) (i) :
    (F.inc i).rev ≫ₖ R i ≫ₖ F'.inc i ≤ F.zipRel F' R := by
  simp only [zipRel, seq_assoc]
  exact Finset.le_sup (f := fun i => (F.inc i).rev ≫ₖ R i ≫ₖ F'.inc i) (mem_univ i)

theorem prod_zip [Fintype κ] (F F' : FrameSum S κ) (X Y : κ → Cut S) :
    (F.zip X).prod (F'.zip Y) = F.zipRel F' (fun i => (X i).prod (Y i)) := by
  simp only [zip, prod_finset_sup, zipRel, seq_prod, rev_rev, prod_seq]

namespace Good

variable [Fintype κ] [Nonempty κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h h'

theorem zipRel_zero :
    F.zipRel F' (fun i => (J i).zero (J' i)) = I.zero I' := by
  simp only [Ivl.zero, ← prod_zip, h.zip_hi, h'.zip_lo]

omit [Nonempty κ] in
theorem dom_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).dom = F.zip (fun i => (R i).dom) := by
  unfold zipRel zip
  rw [dom_finset_sup]
  congr 1
  funext i
  rw [(h'.inc_hom i).dom_seq ((h.inc_hom i).rel.rev.seq (hr i)), dom_seq, rev_rev]

omit [Nonempty κ] in
theorem ran_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).ran = F'.zip (fun i => (R i).ran) := by
  rw [← dom_rev, rev_zipRel, h'.dom_zipRel h fun i => (hr i).rev]
  simp only [dom_rev]

include h'' in
theorem seq_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J' i) (J'' i)) :
    F.zipRel F' R ≫ₖ F'.zipRel F'' T = F.zipRel F'' (fun i => R i ≫ₖ T i) := by
  refine h.ext_rel h'' ((h.rel_zipRel h' _).seq (h'.rel_zipRel h'' _)) (h.rel_zipRel h'' _)
    fun x u y v a b => ?_
  rw [pair_mem_seq, h.mem_zipRel h'' (fun i => (hr i).seq (ht i)) a b]
  simp only [pair_mem_seq]
  constructor
  · rintro ⟨z, hx, hy⟩ i
    obtain ⟨w, c⟩ := h'.exists_coord ((h.rel_zipRel h' R).ran_le (mem_ran_of hx))
    exact ⟨_, (h.mem_zipRel h' hr a c).mp hx i, (h'.mem_zipRel h'' ht c b).mp hy i⟩
  · intro m
    choose w hx hy using m
    obtain ⟨z, c⟩ := h'.exists_coord_of_hi fun i => (hr i).ran_le (mem_ran_of (hx i))
    exact ⟨_, (h.mem_zipRel h' hr a c).mpr hx, (h'.mem_zipRel h'' ht c b).mpr hy⟩

theorem image_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (hx : ∀ i, (J i).Has (X i)) :
    (F.zipRel F' R).image (F.zip X) = F'.zip (fun i => (R i).image (X i)) := by
  have p (i) : ((X i).prod (X i)).Rel (J i) (J i) :=
    ⟨prod_mono (hx i).1 (hx i).1, prod_mono (hx i).2 (hx i).2⟩
  have e := h.seq_zipRel h h' p hr
  simp only [← prod_zip, prod_seq, prod_inj] at e
  exact e.2

theorem mulVal_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).mulVal = F'.zip (fun i => (R i).mulVal) := by
  rw [← (h.rel_zipRel h' R).image_lo, ← h.zip_lo,
    h.image_zipRel h' hr (fun i => (J i).has_lo)]
  exact congrArg F'.zip (funext fun i => (hr i).image_lo)

theorem ker_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).ker = F.zip (fun i => (R i).ker) := by
  rw [← mulVal_rev, rev_zipRel, h'.mulVal_zipRel h fun i => (hr i).rev]
  simp only [mulVal_rev]

theorem hom_zipRel (hr : ∀ i, (R i).Hom (J i) (J' i)) : (F.zipRel F' R).Hom I I' where
  rel := h.rel_zipRel h' _
  dom := by
    rw [h.dom_zipRel h' fun i => (hr i).rel, ← h.zip_hi]
    exact congrArg F.zip (funext fun i => (hr i).dom)
  mulVal := by
    rw [h.mulVal_zipRel h' fun i => (hr i).rel, ← h'.zip_lo]
    exact congrArg F'.zip (funext fun i => (hr i).mulVal)

theorem iso_zipRel (hr : ∀ i, (R i).Iso (J i) (J' i)) : (F.zipRel F' R).Iso I I' where
  hom := h.hom_zipRel h' fun i => (hr i).hom
  rev_hom := by rw [rev_zipRel]; exact h'.hom_zipRel h fun i => (hr i).rev_hom

theorem proj_zipRel_proj (hr : ∀ i, (R i).Rel (J i) (J' i)) (i) :
    (F.proj i).rev ≫ₖ F.zipRel F' R ≫ₖ F'.proj i = R i := by
  refine ext_pair fun x y => ?_
  simp only [pair_mem_seq, pair_mem_rev]
  constructor
  · rintro ⟨s, hs, t, e, ht⟩
    obtain ⟨u, a⟩ := h.exists_coord ((h.proj_hom i).rel.dom_le (mem_dom_of hs))
    obtain ⟨v, b⟩ := h'.exists_coord ((h'.proj_hom i).rel.dom_le (mem_dom_of ht))
    exact of_sub_mem_mulVal
      (of_sub_mem_ker ((h.mem_zipRel h' hr a b).mp e i)
        ((hr i).lo_le_ker ((h.proj_hom i).sub_mem hs (a i))))
      ((hr i).lo_le_mulVal ((h'.proj_hom i).sub_mem ht (b i)))

  · intro m
    classical
    obtain ⟨s, hs⟩ := (h.inc_hom i).exists_output ((hr i).dom_le (mem_dom_of m))
    obtain ⟨t, ht⟩ := (h'.inc_hom i).exists_output ((hr i).ran_le (mem_ran_of m))
    exact ⟨s, by simpa using h.coord_inc hs i,
      t, F.le_zipRel F' R i ⟨_, hs, _, m, ht⟩, by simpa using h'.coord_inc ht i⟩

theorem zipRel_le_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    F.zipRel F' R ≤ F.zipRel F' T ↔ ∀ i, R i ≤ T i := by
  refine ⟨fun e i => ?_, F.zipRel_mono F'⟩
  rw [← h.proj_zipRel_proj h' hr, ← h.proj_zipRel_proj h' ht]
  exact seq_mono le_rfl (seq_mono e le_rfl)

theorem zipRel_inj (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    F.zipRel F' R = F.zipRel F' T ↔ ∀ i, R i = T i := by
  rw [le_antisymm_iff, h.zipRel_le_zipRel h' hr ht, h.zipRel_le_zipRel h' ht hr, ← forall_and]
  simp only [← le_antisymm_iff]

omit [Nonempty κ] in
theorem sup_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (T) :
    F.zipRel F' R ⊔ F.zipRel F' T = F.zipRel F' (fun i => R i ⊔ T i) := by
  refine le_antisymm (_root_.sup_le (F.zipRel_mono F' fun _ => le_sup_left)
    (F.zipRel_mono F' fun _ => le_sup_right)) ?_
  refine Finset.sup_le fun i _ => ?_
  rw [seq_sup (by rw [ran_rev, (h.inc_hom i).dom]; exact (hr i).dom_le),
    (h'.inc_hom i).sup_seq ((h.inc_hom i).rel.rev.seq (hr i)), seq_assoc, seq_assoc]
  exact sup_le_sup (F.le_zipRel F' R i) (F.le_zipRel F' T i)

theorem inf_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    F.zipRel F' R ⊓ F.zipRel F' T = F.zipRel F' (fun i => R i ⊓ T i) := by
  refine h.ext_rel h' ((h.rel_zipRel h' R).inf (h.rel_zipRel h' T)) (h.rel_zipRel h' _) ?_
  intro x u y v a b

  rw [Cut.mem_inf, h.mem_zipRel h' hr a b, h.mem_zipRel h' ht a b, ← forall_and,
    h.mem_zipRel h' (fun i => (hr i).inf (ht i)) a b]
  exact Iff.rfl

theorem inc_zipRel (hr : ∀ i, (R i).Hom (J i) (J' i)) (i) :
    F.inc i ≫ₖ F.zipRel F' R = R i ≫ₖ F'.inc i := by
  refine (((hr i).seq (h'.inc_hom i)).eq_of_le ((h.inc_hom i).seq (h.hom_zipRel h' hr))
    (le_pair.mpr ?_)).symm
  intro x y hxy
  obtain ⟨s, hs⟩ := (h.inc_hom i).exists_output
    (((hr i).rel.seq (h'.inc_hom i).rel).dom_le (mem_dom_of hxy))
  exact ⟨s, hs, F.le_zipRel F' R i ⟨_, hs, hxy⟩⟩

theorem zipRel_proj (hr : ∀ i, (R i).Hom (J i) (J' i)) (i) :
    F.zipRel F' R ≫ₖ F'.proj i = F.proj i ≫ₖ R i := by
  refine ((h.hom_zipRel h' hr).seq (h'.proj_hom i)).eq_of_le ((h.proj_hom i).seq (hr i))
    (le_pair.mpr ?_)
  intro x y hxy
  obtain ⟨s, hs⟩ := (h.proj_hom i).exists_output
    (((h.rel_zipRel h' R).seq (h'.proj_hom i).rel).dom_le (mem_dom_of hxy))
  refine ⟨s, hs, ?_⟩
  rw [← h.proj_zipRel_proj h' (fun i => (hr i).rel)]
  exact ⟨_, hs, hxy⟩

theorem neg_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    -(F.zipRel F' R) = F.zipRel F' (fun i => -R i) := by
  refine h.ext_rel h' (h.rel_zipRel h' R).neg (h.rel_zipRel h' _) fun x u y v a b => ?_
  rw [pair_mem_neg, h.mem_zipRel h' hr a b.neg, h.mem_zipRel h' (fun i => (hr i).neg) a b]
  simp only [pair_mem_neg, Pi.neg_apply]

theorem add_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    F.zipRel F' R + F.zipRel F' T = F.zipRel F' (fun i => R i + T i) := by
  have iff {A B : Cut S} {x y : Pt S} :
      pair x y ∈ A + B ↔ ∃ z, pair x z ∈ A ∧ pair x (y-z) ∈ B := by
    rw [pair_mem_add]
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩; exact ⟨s, hs, by rwa [add_sub_cancel_left]⟩
    · rintro ⟨s, hs, ht⟩; exact ⟨_, _, hs, ht, add_sub_cancel ..⟩
  refine h.ext_rel h' ((h.rel_zipRel h' R).add (h.rel_zipRel h' T)) (h.rel_zipRel h' _) ?_
  intro x u y v a b
  rw [h.mem_zipRel h' (fun i => (hr i).add (ht i)) a b]
  simp only [iff]

  constructor
  · rintro ⟨z, hz, m⟩ i
    obtain ⟨w, c⟩ := h'.exists_coord ((h.rel_zipRel h' R).ran_le (mem_ran_of hz))
    exact ⟨_, (h.mem_zipRel h' hr a c).mp hz i, (h.mem_zipRel h' ht a (b.sub c)).mp m i⟩
  · intro hm
    choose w hw m using hm
    obtain ⟨z, c⟩ := h'.exists_coord_of_hi fun i => (hr i).ran_le (mem_ran_of (hw i))
    exact ⟨_, (h.mem_zipRel h' hr a c).mpr hw, (h.mem_zipRel h' ht a (b.sub c)).mpr m⟩

theorem sub_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : ∀ i, (T i).Rel (J i) (J' i)) :
    F.zipRel F' R - F.zipRel F' T = F.zipRel F' (fun i => R i - T i) := by
  simp only [Cut.sub_def, h.neg_zipRel h' ht, h.add_zipRel h' hr fun i => (ht i).neg]

theorem hom_zipRel_iff (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).Hom I I' ↔ ∀ i, (R i).Hom (J i) (J' i) := by
  refine ⟨fun g i => ⟨hr i, ?_, ?_⟩, h.hom_zipRel h'⟩
  · apply (h.zip_inj (fun i => (hr i).has_dom) (fun i => (J i).has_hi)).mp _ i
    rw [← h.dom_zipRel h' hr, g.dom, h.zip_hi]
  · apply (h'.zip_inj (fun i => (hr i).has_mulVal) (fun i => (J' i).has_lo)).mp _ i
    rw [← h.mulVal_zipRel h' hr, g.mulVal, h'.zip_lo]

theorem iso_zipRel_iff (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).Iso I I' ↔ ∀ i, (R i).Iso (J i) (J' i) := by
  refine ⟨fun g i => ⟨(h.hom_zipRel_iff h' hr).mp g.hom i, ?_⟩, h.iso_zipRel h'⟩
  exact (h'.hom_zipRel_iff h fun i => (hr i).rev).mp (by rw [← rev_zipRel]; exact g.rev_hom) i

end Good
end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
