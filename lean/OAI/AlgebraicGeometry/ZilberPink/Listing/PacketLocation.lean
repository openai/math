module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.PrimitiveElement

/-!
# Locating a packet

A slot extension by one coordinate — for inputs in the space with
the old coordinates, get an isomorphic slice of a packet.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

/-- How we insert a coordinate. `space` and `amp` on the source
are for the particular problem we want to transfer. -/
structure Stage (I J : FI) where
  slot : T.iext 1 J
  old : I → T.iext 1 J
  ins : ℂ → (I → ℂ) → T.Ext 1 J
  left (a x) : ins a x ∘ old = x
  slot_ins (a x) : ins a x slot = a
  right (z) : ins (z slot) (z ∘ old) = z
  morph (a) : Morph (ins a)
  space : Set (I → ℂ)
  amp : Set (I → ℂ) → ℕ
  sub (a) : MapsTo (ins a) space (T.space 1 J)
  amp_image (a X) : T.amp (ins a '' X) = amp X

abbrev Line : FI := FI.of Unit

def baseStage : Stage T (T.ipow 1) Line where
  slot := .inr ()
  old := Sum.inl
  ins a x := T.pair x (fun _ => a)
  left _ _ := rfl
  slot_ins _ _ := rfl
  right z := by funext j; rcases j with i|⟨⟩ <;> rfl
  morph _ := by fun_prop
  space := T.base 1
  amp := T.a
  sub _ _ h := h
  amp_image _ _ := by rw [Tile.amp, ← image_comp]; exact congrArg _ (image_id _)

def spaceStage (I : FI) : Stage T (T.iext 1 I) (FI.of (I ⊕ Unit)) where
  slot := .inr (.inr ())
  old := Sum.elim Sum.inl (fun i => .inr (.inl i))
  ins a x := T.pair (T.fst x) (Sum.elim (T.snd x) (fun _ => a))
  left _ _ := by funext j; cases j <;> rfl
  slot_ins _ _ := rfl
  right z := by funext j; rcases j with i|(j|⟨⟩) <;> rfl
  morph a := by
    apply T.morph_pair T.morph_fst
    rw [morph_pi_iff]
    rintro (j|_)
    · exact T.morph_snd.apply _
    exact Morph.const a
  space := T.space 1 I
  amp := T.amp
  sub _ _ h := h
  amp_image _ _ := by rw [Tile.amp, ← image_comp]; rfl

namespace Stage

variable {T} {I J : FI} (S : Stage T I J)

def drop (z : T.Ext 1 J) := z ∘ S.old

lemma qdrop : QMorph S.drop := qmorph_pi_iff.mpr fun _ => qmorph_apply _

lemma round (a) (X) : S.drop '' (S.ins a '' X) = X := by
  rw [← image_comp, show S.drop ∘ S.ins a = id from funext (S.left a), image_id]

def plane (a : qbar) := {z : T.Ext 1 J | z S.slot = (a : ℂ)}

def Represents (X : Set (I → ℂ)) (n : ℕ) (p : Set (T.Ext 1 J)) (a : qbar) : Prop :=
  T.IntInput n p ∧ S.drop '' (p ∩ S.plane a) = X ∧ ZC (p \ S.plane a)

lemma exists_rep (hs : T.Spec) (X : Set (I → ℂ)) (c : ZC X) (d : Defined X) (s : X ⊆ S.space) :
    ∃ n p a, S.Represents X n p a := by
  obtain ⟨a,P,f,w,fv⟩ := tag S.old S.slot c d
  obtain ⟨n,hP⟩ := finite_cheap f
  let p := T.space 1 J ∩ Tile.zeros P
  have h : T.IntInput n p := ⟨P,hP,rfl⟩
  refine ⟨n,p,a,h,?_,?_⟩
  · refine image_subset_iff.mpr (fun z hz => (w z hz.2).mp hz.1.2) |>.antisymm ?_
    intro x hx
    have u := S.slot_ins a x
    exact ⟨_, ⟨⟨S.sub _ (s hx), (w _ u).mpr (by rwa [S.left])⟩, u⟩, S.left _ _⟩
  · let bad := ((fun z => z S.slot) '' Tile.zeros P) \ {(a : ℂ)}
    have : p \ S.plane a = p ∩ (fun z => z S.slot) ⁻¹' bad :=
      ext fun z => and_congr_right fun hz =>
        (and_iff_right (mem_image_of_mem _ hz.2)).symm
    rw [this]
    exact (h.zc hs).inter ((zc_finite fv.sdiff).preimage (morph_apply _))

lemma recover {W : Set (T.Ext 1 J)} {a : qbar} (h : W ⊆ S.plane a) :
    S.ins a '' (S.drop '' W) = W := by
  rw [← image_comp]
  convert image_id W using 1
  exact image_congr (fun z hz => show S.ins a (S.drop z) = z by
    rw [← show z S.slot = (a : ℂ) from h hz]
    exact S.right z)

lemma defect_ins (a X) :
    T.defectZ (S.ins a '' X) = S.amp X - (dimZ X : ℤ) := by
  have i := dimZ_image_le S.qdrop.morph (S.ins a '' X)
  rw [S.round] at i
  rw [Tile.defectZ, S.amp_image, (dimZ_image_le (S.morph a) X).antisymm i]

section
variable {S} {X : Set (I → ℂ)} {n : ℕ} {p : Set (T.Ext 1 J)} {a : qbar}
  (h : S.Represents X n p a)
include h

lemma Represents.slice : S.ins a '' X = p ∩ S.plane a := by
  rw [← h.2.1]
  exact S.recover inter_subset_right

lemma Represents.barrier {W} (hi : ZI W) (hw : W ⊆ p)
    (ne : (W ∩ S.plane a).Nonempty) : W ⊆ p ∩ S.plane a := by
  have e := hi.subset_union h.2.2
    (show ZC (S.plane a) from zc_eq (morph_apply _) (Morph.const _))
    (hw.trans (subset_sdiff_union _ _))
  obtain ⟨_,hx,hx'⟩ := ne
  exact subset_inter hw (e.resolve_left fun k => (k hx).2 hx')

lemma Represents.comp (i : ZI X) : Comp p (p ∩ S.plane a) := by
  have hi : ZI (p ∩ S.plane a) := h.slice ▸ i.image (S.morph _)
  exact ⟨hi, inter_subset_left, fun _ hw sub s => sub.antisymm (h.barrier hw s
    (hi.nonempty.mono (subset_inter sub inter_subset_right)))⟩

lemma Represents.opt (ha : ClosureInvariant S.amp) {Z} (ho : OptimalFor S.amp X Z) :
    T.Opt p (S.ins a '' Z) := by
  have sub : S.ins a '' Z ⊆ p ∩ S.plane a := h.slice ▸ image_mono ho.subset
  have i := ho.irr.image (S.morph a)
  refine (OptimalFor.iff_all T.amp_stable).mpr ⟨i, sub.trans inter_subset_left, ?_⟩
  intro W iw sw k
  have bw := h.barrier iw sw (i.nonempty.mono
    (subset_inter k.1 (sub.trans inter_subset_right)))
  have e := S.recover (bw.trans inter_subset_right)
  change T.defectZ _ < T.defectZ _
  rw [S.defect_ins, ← e, S.defect_ins]
  refine ho.lt_of_ssubset ha (iw.image S.qdrop.morph)
    (h.2.1 ▸ image_mono bw) ⟨?_, fun b => k.2 (e ▸ image_mono b)⟩
  simpa only [S.round] using image_mono (f := S.drop) k.1

end

variable [ERep T.I] [Easy T.I] [ERep J] [Easy J]

lemma eff_plane : Eff S.plane := by
  have := Easy.can.of_finData S.slot
  eff_intro a
  eff_apply eff_affine
  · exact coded_equal (qmorph_apply _) (qmorph_const fun σ => by
      rw [qconj_complex]; exact σ.commutes a)
  · unfold plane; esa_eff

variable [ERep I] [Easy I]

lemma eff_drop : Eff (fun s => S.drop '' s) := eff_image S.qdrop

lemma can_rep (hs : T.Spec) : Can (INPUT X, ALL (_ : ZC X) (_ : X ⊆ S.space),
    FIND b : ℕ × Set (T.Ext 1 J) × qbar, S.Represents X b.1 b.2.1 b.2.2) := by
  have := S.eff_drop
  have := S.eff_plane
  have := eff_packet hs (J := J)
  eff_intro (X,hX) c s
  eff_obtain b hb : FIND b : ℕ × {p // Coded p} × qbar, S.Represents X b.1 b.2.1.val b.2.2
  · eff_search
    · obtain ⟨n,p,a,h⟩ := S.exists_rep hs X c (coded hX).defined s
      exact ⟨(n, ⟨p,⟨(h.1.zc hs).zk,h.1.defined hs⟩⟩, a), h⟩
    · eff
    · unfold Represents; eff
  eff_use (b.1,b.2.1.val,b.2.2)
  · eff
  · exact hb

end Stage
end OAI.AlgebraicGeometry.ZilberPink.Listing
