module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameZip

/-!
# Composition of finite direct sums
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

variable {η : Type}

/-! ## Reindexing -/

/-- Pull back along a reindexing. -/
@[simps]
def reindex (F : FrameSum S κ) (e : η → κ) : FrameSum S η where
  inc i := F.inc (e i)
  proj i := F.proj (e i)

section Reindex

variable [Fintype κ] [Fintype η]

private theorem sup_surj {e : η → κ} (he : Function.Surjective e) (X : κ → Cut S) :
    (univ.sup fun i => X (e i)) = univ.sup X := by
  apply eq_of_forall_ge_iff
  intro z
  simpa only [Finset.sup_le_iff, mem_univ, true_implies] using
    (he.forall (p := fun i => X i ≤ z)).symm

theorem Good.reindex_of_bijective (h : F.Good I J) {e : η → κ} (he : Function.Bijective e) :
    (F.reindex e).Good I (fun i => J (e i)) where
  inc_hom i := h.inc_hom (e i)
  proj_hom i := h.proj_hom (e i)
  inc_proj i := h.inc_proj (e i)
  inc_proj_ne hij := h.inc_proj_ne (he.injective.ne hij)
  full := (sup_surj he.surjective (fun i => (F.inc i).ran)).trans h.full

theorem Good.reindex (h : F.Good I J) (e : η ≃ κ) :
    (F.reindex e).Good I (fun i => J (e i)) :=
  h.reindex_of_bijective e.bijective

theorem zip_reindex (F : FrameSum S κ) (e : η ≃ κ) (X : κ → Cut S) :
    (F.reindex e).zip (fun i => X (e i)) = F.zip X :=
  sup_surj e.surjective (fun i => (F.inc i).image (X i))

theorem zipRel_reindex (F F' : FrameSum S κ) (e : η ≃ κ) (R : κ → Cut S) :
    (F.reindex e).zipRel (F'.reindex e) (fun i => R (e i)) = F.zipRel F' R :=
  sup_surj e.surjective (fun i => ((F.inc i).rev ≫ₖ R i) ≫ₖ F'.inc i)

end Reindex

/-! ## Flattening -/

/-- Compose frames, flattening a direct sum of direct sums. -/
@[simps]
def comp (F : FrameSum S κ) (G : κ → FrameSum S η) : FrameSum S (κ × η) where
  inc p := (G p.1).inc p.2 ≫ₖ F.inc p.1
  proj p := F.proj p.1 ≫ₖ (G p.1).proj p.2

namespace Good

variable [Fintype κ] [Fintype η]

private theorem sup_prod (X : κ × η → Cut S) :
    univ.sup X = univ.sup fun i => univ.sup fun j => X (i, j) := by
  apply eq_of_forall_ge_iff
  intro z
  simp [Finset.sup_le_iff]

variable [Nonempty η] {G G' : κ → FrameSum S η} {K K' : κ → η → Ivl S}
variable (h : F.Good I J) (k : ∀ i, (G i).Good (J i) (K i))
include h k

theorem zip_comp (X : κ × η → Cut S) :
    (F.comp G).zip X = F.zip (fun i => (G i).zip fun j => X (i, j)) := by
  unfold zip
  rw [sup_prod]
  congr 1
  funext i
  rw [(h.inc_hom i).image_univ_sup fun j => ((k i).inc_hom j).rel.has_image _]
  simp only [comp_inc, image_seq]

theorem comp : (F.comp G).Good I (fun p => K p.1 p.2) where
  inc_hom p := ((k _).inc_hom _).seq (h.inc_hom _)
  proj_hom p := (h.proj_hom _).seq ((k _).proj_hom _)
  inc_proj p := by
    rw [comp_inc, comp_proj, seq_assoc, ← seq_assoc (F.inc _), h.inc_proj,
      ((k _).proj_hom _).rel.ident_seq, (k _).inc_proj]
  inc_proj_ne := by
    rintro ⟨i, j⟩ ⟨s, t⟩ n
    simp only [comp_inc, comp_proj]
    rw [seq_assoc, ← seq_assoc (F.inc _)]
    by_cases e : i = s
    · subst s
      rw [h.inc_proj, ((k _).proj_hom _).rel.ident_seq]
      exact (k _).inc_proj_ne fun e => n (by rw [e])
    · rw [h.inc_proj_ne e, ((k _).proj_hom _).zero_seq, ((k _).inc_hom _).seq_zero]
  full := by
    rw [sup_prod, ← h.full]
    congr 1
    funext i
    simp only [comp_inc, ran_seq]
    rw [← (h.inc_hom i).image_univ_sup (fun j => ((k i).inc_hom j).rel.has_ran),
      (k i).full, (h.inc_hom i).rel.image_hi]

theorem zipRel_comp (h' : F'.Good I' J') (k' : ∀ i, (G' i).Good (J' i) (K' i))
    (R : κ × η → Cut S) :
    (F.comp G).zipRel (F'.comp G') R =
      F.zipRel F' (fun i => (G i).zipRel (G' i) fun j => R (i, j)) := by
  unfold zipRel
  rw [sup_prod]
  congr 1
  funext i
  rw [seq_finset_sup univ_nonempty, finset_sup_seq univ_nonempty]
  · simp only [comp_inc, rev_seq, seq_assoc]
  · intro j _
    rw [← seq_assoc, (h'.inc_hom i).dom]
    exact (ran_seq_le ..).trans ((k' i).inc_hom j).rel.ran_le
  · intro j _
    rw [seq_assoc, dom_seq, rev_rev, ran_rev, (h.inc_hom i).dom]
    exact (((k i).inc_hom j).rel.has_image _).2

end Good

/-! ## Trivial frames -/

@[simps]
def ident (κ : Type) (I : Ivl S) : FrameSum S κ where
  inc _ := I.ident
  proj _ := I.ident

theorem good_ident (κ : Type) [Fintype κ] [Nonempty κ] [Subsingleton κ] (I : Ivl S) :
    (ident κ I).Good I (fun _ => I) where
  inc_hom _ := I.hom_ident
  proj_hom _ := I.hom_ident
  inc_proj _ := I.rel_ident.seq_ident
  inc_proj_ne e := (e (Subsingleton.elim ..)).elim
  full := (sup_const univ_nonempty I.ident.ran).trans I.ran_ident

end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
