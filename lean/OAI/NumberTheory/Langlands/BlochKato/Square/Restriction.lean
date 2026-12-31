module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Restriction identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

section

variable {S : PP Mat} {I J K I' J' : Ivl S} {a b x y : Cut S}

theorem hom_restrict (h : a.Hom I J) (i : I'.IsSub I) (j : J'.IsSub J)
    (g : a.image I'.hi ≤ J'.hi) :
    (I'.ident ≫ₖ a).Hom I' J' := by
  have k := h.fits_sub i j g
  rw [← k.wrap_eq_ident_seq (by rw [j.lo_eq,h.mulVal])]
  exact k.hom_wrap

theorem pre_restrict (h : a.Hom I J) (i : I'.IsSub I) (j : J'.IsSub J)
    (k : (I'.ident ≫ₖ a).Hom I' J') (hx : J.Has x) :
    (I'.ident ≫ₖ a).rev.image (J'.hi ⊓ x) = I'.hi ⊓ a.rev.image x := by
  have c : J'.hi ⊓ x = J'.ident.image x := by
    rw [Ivl.image_ident,j.clamp hx,inf_comm]
  rw [c, ← Cut.image_seq, k.rel.rev.ident_seq, Cut.rev_seq, Cut.image_seq,
    Ivl.rev_ident,Ivl.image_ident,i.clamp (h.rel.rev.has_image _),inf_comm]

theorem pre_le (h : a.Epic I J) (hx : J.Has x) (hy : J.Has y) :
    a.rev.image x ≤ a.rev.image y ↔ x ≤ y :=
  ⟨fun d => (h.image_rev_image hx).symm.trans_le
    ((Cut.image_mono le_rfl d).trans_eq (h.image_rev_image hy)), Cut.image_mono le_rfl⟩

theorem pre_inj (h : a.Epic I J) (hx : J.Has x) (hy : J.Has y) :
    a.rev.image x = a.rev.image y ↔ x = y := by
  simp only [le_antisymm_iff,pre_le h hx hy,pre_le h hy hx]

theorem pre_sup (h : a.Epic I J) (hx : J.Has x) (hy : J.Has y) :
    a.rev.image (x ⊔ y) = a.rev.image x ⊔ a.rev.image y := by
  have t := h.hom.rev_image_image ((h.rel.rev.has_image x).sup (h.rel.rev.has_image y))
  rw [h.hom.image_sup (h.rel.rev.has_image x),h.image_rev_image hx,h.image_rev_image hy] at t
  rw [t,sup_assoc]
  have k := Cut.image_mono (le_refl a.rev) hy.1
  rw [h.rel.rev.image_lo,Cut.mulVal_rev] at k
  rw [sup_eq_left.mpr k]

theorem pre_stitch (h : Cut.Junction I J K a b) (hx : J.Has x) :
    b.rev.image ((a.rev ≫ₖ b).image x) = a.rev.image x := by
  conv_lhs => lhs; rw [← h.w]
  rw [Cut.rev_seq,Cut.image_seq,h.iso.rev_image_image hx]

theorem junction_iso (h : Cut.Junction I J K a b) {t : Cut S} (u : t.Iso K J') :
    Cut.Junction I J J' a (b ≫ₖ t) where
  left := h.left
  right := h.right.seq u.epic
  ker := by rw [h.ker,Cut.ker_seq,u.ker,h.right.rel.rev.image_lo,Cut.mulVal_rev]

end

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
variable {I J K : Ivl S} {a x y : Cut S}

theorem epic_of_gap [IsOrderedAddMonoid A] (h : a.Hom I J)
    (e : I.hi.gap a.ker = J.rk) : a.Epic I J where
  hom := h
  ran := by
    rw [← h.rel.image_hi, ← (h.rel.has_image _).size_eq_rk,
      h.size_image_eq_gap I.has_hi,e]

theorem epic_wk (h : a.Epic I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K a) :
    (I.wk J a K).Epic (I ⊗ᵥ K) (J ⊗ᵥ K) where
  hom := h.hom.wk b i j r
  ran := by rw [Ivl.ran_wk _ _ b r,h.ran,Ivl.cyl_hi]

/-- Reverse corect test. For epics no cross-apartness of entries is needed. -/
theorem pre_corect (h : a.Epic I J) (hx : J.Has x) (hy : K.Has y)
    (b : K.Bare) (i : Apart (K,y) I) (j : Apart (K,y) J)
    (r : Apart (K,y) a) (d : Apart K x) :
    (I.wk J a K).rev.image (J.corect K x y) = I.corect K (a.rev.image x) y := by
  have u {Z : Type} [MulAction Sym Z] {z : Z} (p : Apart K z) :
      Apart (K,K.lo) z := (p.symm.prod p.symm.loK).symm
  have i' := i.symm.fst.symm
  have j' := j.symm.fst.symm
  have r' := r.symm.fst.symm
  rw [Ivl.corect_eq hx hy, ← Ivl.corect_lo_right hx, ← Ivl.corect_lo_left _ hy,
    pre_sup (epic_wk h b i' j' r') (hx.corect K.has_lo) (J.has_lo.corect hy),
    h.hom.rev_image_corect hx K.has_lo b (u i') (u j') (u r') (u d),
    h.hom.rev_image_corect J.has_lo hy b i j r j.loK,
    Ivl.corect_lo_right (h.rel.rev.has_image x),
    Ivl.corect_eq (h.rel.rev.has_image J.lo) hy,Ivl.corect_eq (h.rel.rev.has_image x) hy,
    ← sup_assoc,sup_eq_left.mpr (Ivl.cyl_mono _ _ (Cut.image_mono le_rfl hx.1))]

end OAI.NumberTheory.Langlands.BlochKato.Square
