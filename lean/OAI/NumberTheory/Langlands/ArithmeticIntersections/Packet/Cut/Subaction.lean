module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Subactions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat} {I J K i j k : Ivl S}
variable {a b A B x : Cut S}

/-- Restriction to a subobject. -/
structure Subaction (i j I J : Ivl S) (a A : Cut S) : Prop where
  source : i.IsSub I
  target : j.IsSub J
  hom : a.Hom i j
  ambient : A.Hom I J
  eq : a = i.ident ≫ₖ A

lemma Hom.subaction (h : A.Hom I J) (hi : i.IsSub I) (hj : j.IsSub J)
    (hij : A.image i.hi ≤ j.hi) : Subaction i j I J (i.ident ≫ₖ A) A where
  source := hi
  target := hj
  ambient := h
  eq := rfl
  hom := by
    have f := h.fits_sub hi hj hij
    rw [← f.wrap_eq_ident_seq (by rw [hj.lo_eq,h.mulVal])]
    exact f.hom_wrap

namespace Subaction

variable (h : Subaction i j I J a A)
include h

lemma image (hx : i.Has x) : a.image x = A.image x := by
  rw [h.eq,image_seq,hx.image_ident]

lemma ran : a.ran = A.image i.hi := by
  rw [← h.image i.has_hi,h.hom.rel.image_hi]

lemma epic (e : A.image i.hi = j.hi) : a.Epic i j := ⟨h.hom,h.ran.trans e⟩

lemma preimage (x) : a.rev.image x = i.hi ⊓ A.rev.image x := by
  rw [h.eq,rev_seq,image_seq,Ivl.rev_ident,Ivl.image_ident,
    h.source.clamp (h.ambient.rel.rev.has_image x), inf_comm]

lemma ker : a.ker = i.hi ⊓ A.ker := by
  simpa using h.preimage ⊥

lemma le : a ≤ A := by
  rw [h.eq]
  exact (seq_mono h.source.fwd.ident_le le_rfl).trans h.ambient.rel.ident_seq.le

lemma seq (g : Subaction j k J K b B) : Subaction i k I K (a ≫ₖ b) (A ≫ₖ B) where
  source := h.source
  target := g.target
  hom := h.hom.seq g.hom
  ambient := h.ambient.seq g.ambient
  eq := by rw [g.eq,← seq_assoc,h.hom.rel.seq_ident,h.eq,seq_assoc]

lemma unique (g : Subaction i j I J b B) (e : A = B) : a = b := by
  rw [h.eq,g.eq,e]

lemma ident (e : A = I.ident) : a = i.ident := by
  rw [h.eq,e,h.source.within.seq_ident]

lemma preimage_inf (hx : J.Has x) :
    a.rev.image (j.hi ⊓ x) = i.hi ⊓ A.rev.image x := by
  rw [← h.preimage,inf_comm j.hi, ← h.target.clamp hx, ← Ivl.image_ident, ← image_seq,
    h.hom.rel.rev.ident_seq]

lemma step {i' j' : Ivl S} (hi : i.Fwd i') (hj : j.Fwd j') (hb : b.Hom i' j') (hle : A ≤ b) :
    a ≫ₖ j.step j' = i.step i' ≫ₖ b :=
  (hi.sq hj h.hom hb).mpr (h.le.trans hle)

end Subaction
end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
