module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAlg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl

/-!
# Relations and maps on subquotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
variable {S : PP Mat} {I J K : Ivl S} {R T X Y : Cut S}

namespace Cut

namespace Rel

theorem mk (d : R.dom ≤ I.hi) (r : R.ran ≤ J.hi)
    (k : I.lo ≤ R.ker) (m : J.lo ≤ R.mulVal) : R.Rel I J :=
  ⟨prod_le.mpr ⟨k, m⟩, le_prod.mpr ⟨d, r⟩⟩

variable (h : R.Rel I J)
include h

theorem dom_le : R.dom ≤ I.hi := (le_prod.mp h.2).1
theorem ran_le : R.ran ≤ J.hi := (le_prod.mp h.2).2
theorem lo_le_ker : I.lo ≤ R.ker := (prod_le.mp h.1).1
theorem lo_le_mulVal : J.lo ≤ R.mulVal := (prod_le.mp h.1).2

theorem has_dom : I.Has R.dom := ⟨h.lo_le_ker.trans (ker_le_dom _), h.dom_le⟩
theorem has_ran : J.Has R.ran := ⟨h.lo_le_mulVal.trans (mulVal_le_ran _), h.ran_le⟩
theorem has_ker : I.Has R.ker := ⟨h.lo_le_ker, (ker_le_dom _).trans h.dom_le⟩
theorem has_mulVal : J.Has R.mulVal := ⟨h.lo_le_mulVal, (mulVal_le_ran _).trans h.ran_le⟩

theorem has_image (X) : J.Has (R.image X) :=
  ⟨h.lo_le_mulVal.trans (mulVal_le_image ..), (image_le_ran ..).trans h.ran_le⟩

theorem image_lo : R.image I.lo = R.mulVal := image_eq_mulVal h.lo_le_ker

theorem image_hi : R.image I.hi = R.ran := image_eq_ran h.dom_le

theorem sup (g : T.Rel I J) : (R ⊔ T).Rel I J := Ivl.Has.sup h g

theorem inf (g : T.Rel I J) : (R ⊓ T).Rel I J := Ivl.Has.inf h g

theorem rev : R.rev.Rel J I := by
  apply mk
  · rw [dom_rev]; exact h.ran_le
  · rw [ran_rev]; exact h.dom_le
  · rw [ker_rev]; exact h.lo_le_mulVal
  · rw [mulVal_rev]; exact h.lo_le_ker

theorem seq (g : T.Rel J K) : (R ≫ₖ T).Rel I K := by
  apply mk
  · rw [dom_seq]; exact (h.rev.has_image _).2
  · rw [ran_seq]; exact (g.has_image _).2
  · rw [ker_seq]; exact (h.rev.has_image _).1
  · rw [mulVal_seq]; exact (g.has_image _).1

end Rel

namespace Hom

variable (h : R.Hom I J)
include h

theorem exists_output {x} (hx : x ∈ I.hi) : ∃ y, pair x y ∈ R :=
  mem_dom.mp (by rwa [h.dom])

theorem sub_mem {x y y'} (hy : pair x y ∈ R) (hy' : pair x y' ∈ R) :
    y - y' ∈ J.lo := by
  rw [← h.mulVal]
  exact sub_mem_mulVal hy hy'

theorem image_lo : R.image I.lo = J.lo := by rw [h.rel.image_lo, h.mulVal]

theorem dom_seq (g : T.Rel K I) : (T ≫ₖ R).dom = T.dom := by
  rw [Cut.dom_seq, h.dom, g.rev.image_hi, ran_rev]

theorem mulVal_seq (g : T.Rel J K) : (R ≫ₖ T).mulVal = T.mulVal := by
  rw [Cut.mulVal_seq, h.mulVal, g.image_lo]

theorem seq (g : T.Hom J K) : (R ≫ₖ T).Hom I K where
  rel := h.rel.seq g.rel
  dom := by rw [g.dom_seq h.rel, h.dom]
  mulVal := by rw [h.mulVal_seq g.rel, g.mulVal]

theorem eq_of_le (g : T.Hom I J) (e : R ≤ T) : R = T :=
  eq_of_dom_mulVal e (by rw [g.dom, h.dom]) (by rw [g.mulVal, h.mulVal])

theorem image_le_iff (hx : I.Has X) (hy : J.Has Y) :
    R.image X ≤ Y ↔ X ≤ R.rev.image Y :=
  Cut.image_le_iff (hx.2.trans h.dom.ge) (h.mulVal.le.trans hy.1)

theorem rev_image_image (hx : I.Has X) : R.rev.image (R.image X) = X ⊔ R.ker := by
  rw [Cut.rev_image_image, h.dom, inf_of_le_left hx.2]

theorem image_rev_image (hy : J.Has Y) : R.image (R.rev.image Y) = Y ⊓ R.ran := by
  rw [Cut.image_rev_image, h.mulVal,
    sup_of_le_left (le_inf hy.1 h.rel.has_ran.1)]

theorem image_sup (hx : I.Has X) (Y) : R.image (X ⊔ Y) = R.image X ⊔ R.image Y :=
  Cut.image_sup (hx.2.trans h.dom.ge) Y

theorem rev_image_inf (hx : J.Has X) (Y) :
    R.rev.image (X ⊓ Y) = R.rev.image X ⊓ R.rev.image Y :=
  Cut.image_inf (by rw [ker_rev, h.mulVal]; exact hx.1) Y

theorem sup_seq (g : T.Rel K I) (X) : (T ⊔ X) ≫ₖ R = (T ≫ₖ R) ⊔ (X ≫ₖ R) :=
  Cut.sup_seq (g.ran_le.trans h.dom.ge) X

theorem seq_inf (g : T.Rel J K) (X) : R ≫ₖ (T ⊓ X) = (R ≫ₖ T) ⊓ (R ≫ₖ X) :=
  Cut.seq_inf (h.mulVal.le.trans g.lo_le_ker) X

end Hom

namespace Iso

variable (h : R.Iso I J)
include h

theorem rev : R.rev.Iso J I :=
  ⟨h.rev_hom, by rw [rev_rev]; exact h.hom⟩

theorem seq (g : T.Iso J K) : (R ≫ₖ T).Iso I K where
  hom := h.hom.seq g.hom
  rev_hom := by rw [rev_seq]; exact g.rev_hom.seq h.rev_hom

theorem rel : R.Rel I J := h.hom.rel

theorem dom : R.dom = I.hi := h.hom.dom
theorem mulVal : R.mulVal = J.lo := h.hom.mulVal
theorem ran : R.ran = J.hi := by rw [← dom_rev, h.rev_hom.dom]
theorem ker : R.ker = I.lo := by rw [← mulVal_rev, h.rev_hom.mulVal]

theorem image_lo : R.image I.lo = J.lo := h.hom.image_lo
theorem image_hi : R.image I.hi = J.hi := by rw [h.rel.image_hi, h.ran]

theorem rev_image_image (hx : I.Has X) : R.rev.image (R.image X) = X := by
  rw [h.hom.rev_image_image hx, h.ker, sup_of_le_left hx.1]

theorem image_rev_image (hy : J.Has Y) : R.image (R.rev.image Y) = Y := by
  rw [h.hom.image_rev_image hy, h.ran, inf_of_le_left hy.2]

theorem image_sup (hx : I.Has X) (Y) : R.image (X ⊔ Y) = R.image X ⊔ R.image Y :=
  h.hom.image_sup hx Y

theorem image_inf (hx : I.Has X) (Y) : R.image (X ⊓ Y) = R.image X ⊓ R.image Y :=
  Cut.image_inf (h.ker.le.trans hx.1) Y

end Iso

theorem Hom.iso (h : R.Hom I J) (k : R.ker = I.lo) (r : R.ran = J.hi) :
    R.Iso I J :=
  ⟨h, h.rel.rev, by rw [dom_rev, r], by rw [mulVal_rev, k]⟩

end Cut

/-! ## Identity -/

namespace Ivl

open Cut
variable (I)

@[simp] theorem ker_ident : I.ident.ker = I.lo := by
  refine Cut.ext fun x => ?_
  rw [mem_ker, pair_mem_ident, sub_zero]
  exact ⟨And.right, fun hx => ⟨I.le hx, hx⟩⟩

@[simp] theorem rev_ident : I.ident.rev = I.ident := by
  have h {x y} (h : pair x y ∈ I.ident) : pair y x ∈ I.ident := by
    rw [pair_mem_ident] at *
    exact ⟨by simpa only [sub_sub_cancel] using sub_mem h.1 (I.le h.2),
      by rw [← neg_sub]; exact neg_mem h.2⟩
  exact ext_pair fun _ _ => ⟨h, h⟩

@[simp] theorem mulVal_ident : I.ident.mulVal = I.lo := by
  rw [← ker_rev, rev_ident, ker_ident]

@[simp] theorem dom_ident : I.ident.dom = I.hi := by
  refine Cut.ext fun x => ?_
  rw [mem_dom]
  constructor
  · rintro ⟨y, h⟩; exact h.1
  · exact fun hx => ⟨x, pair_mem_ident.mpr ⟨hx, by simp⟩⟩

@[simp] theorem ran_ident : I.ident.ran = I.hi := by
  rw [← dom_rev, rev_ident, dom_ident]

theorem rel_ident : I.ident.Rel I I := by apply Rel.mk <;> simp

theorem hom_ident : I.ident.Hom I I := ⟨I.rel_ident, I.dom_ident, I.mulVal_ident⟩

theorem iso_ident : I.ident.Iso I I := I.hom_ident.iso I.ker_ident I.ran_ident

theorem image_ident (X) : I.ident.image X = I.clamp X := by
  refine Cut.ext fun y => ?_
  rw [clamp, mem_sup, mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [pair_mem_ident] at h
    exact ⟨x, ⟨hx, h.1⟩, y - x, by rw [← neg_sub]; exact neg_mem h.2, add_sub_cancel ..⟩
  · rintro ⟨x, ⟨hx, hx'⟩, z, hz, rfl⟩
    exact ⟨x, hx, pair_mem_ident.mpr ⟨hx', by rw [sub_add_eq_sub_sub, sub_self, zero_sub]; exact neg_mem hz⟩⟩

variable {I}

theorem Has.image_ident (h : I.Has X) : I.ident.image X = X := by
  rw [I.image_ident, h.clamp_eq]

end Ivl

namespace Cut

theorem ident_seq (d : R.dom ≤ I.hi) (k : I.lo ≤ R.ker) : I.ident ≫ₖ R = R := by
  refine ext_pair fun x y => ?_
  rw [pair_mem_seq]
  constructor
  · rintro ⟨z, hz, h⟩
    exact of_sub_mem_ker h (k hz.2)
  · intro h
    exact ⟨x, I.pair_mem_ident.mpr ⟨d (mem_dom_of h), by simp⟩, h⟩

theorem seq_ident (d : R.ran ≤ J.hi) (k : J.lo ≤ R.mulVal) : R ≫ₖ J.ident = R := by
  rw [← rev_inj, rev_seq, J.rev_ident]
  exact ident_seq (by rwa [dom_rev]) (by rwa [ker_rev])

theorem Rel.ident_seq (h : R.Rel I J) : I.ident ≫ₖ R = R :=
  Cut.ident_seq h.dom_le h.lo_le_ker

theorem Rel.seq_ident (h : R.Rel I J) : R ≫ₖ J.ident = R :=
  Cut.seq_ident h.ran_le h.lo_le_mulVal

/-- The composite of a relation with its converse is the identity on
the domain modulo kernel. -/
theorem seq_rev (d : R.dom = I.hi) (k : R.ker = I.lo) : R ≫ₖ R.rev = I.ident := by
  refine ext_pair fun x x' => ?_
  rw [pair_mem_seq, Ivl.pair_mem_ident, ← d, ← k]
  simp only [pair_mem_rev]
  constructor
  · rintro ⟨y, h, h'⟩
    exact ⟨mem_dom_of h, sub_mem_ker h h'⟩
  · rintro ⟨⟨y, h⟩, e⟩
    exact ⟨y, h, of_sub_mem_ker h (by rw [← neg_sub]; exact neg_mem e)⟩

theorem rev_seq_self (d : R.ran = J.hi) (k : R.mulVal = J.lo) : R.rev ≫ₖ R = J.ident := by
  simpa only [rev_rev] using seq_rev ((dom_rev R).trans d) ((ker_rev R).trans k)

theorem Iso.seq_rev (h : R.Iso I J) : R ≫ₖ R.rev = I.ident := Cut.seq_rev h.dom h.ker

theorem Iso.rev_seq_self (h : R.Iso I J) : R.rev ≫ₖ R = J.ident :=
  Cut.rev_seq_self h.ran h.mulVal

theorem Iso.seq_rev_assoc (h : R.Iso I J) (g : T.Rel I K) : R ≫ₖ R.rev ≫ₖ T = T := by
  rw [← seq_assoc, h.seq_rev, g.ident_seq]

theorem Iso.rev_seq_self_assoc (h : R.Iso I J) (g : T.Rel J K) : R.rev ≫ₖ R ≫ₖ T = T := by
  rw [← seq_assoc, h.rev_seq_self, g.ident_seq]

theorem ker_le_seq (R T : Cut S) : R.ker ≤ (R ≫ₖ T).ker := by
  rw [ker_seq, ← mulVal_rev]
  exact mulVal_le_image ..

theorem ran_seq_le (R T : Cut S) : (R ≫ₖ T).ran ≤ T.ran := by
  rw [ran_seq]; exact image_le_ran ..

theorem Rel.ker_of_inverse (h : R.Rel I J) (e : R ≫ₖ T = I.ident) : R.ker = I.lo := by
  refine le_antisymm ((ker_le_seq R T).trans ?_) h.lo_le_ker
  rw [e, I.ker_ident]

theorem Rel.ran_of_inverse (h : R.Rel I J) (e : T ≫ₖ R = J.ident) : R.ran = J.hi := by
  refine le_antisymm h.ran_le (le_trans ?_ (ran_seq_le T R))
  rw [e, J.ran_ident]

theorem Rel.iso_of_inverse (h : R.Rel I J) (e : R ≫ₖ T = I.ident) (e' : T ≫ₖ R = J.ident) :
    R.Iso I J := by
  have f : T.rev ≫ₖ R.rev = I.ident := by rw [← rev_seq, e, I.rev_ident]
  have f' : R.rev ≫ₖ T.rev = J.ident := by rw [← rev_seq, e', J.rev_ident]
  exact ⟨⟨h,
    (ran_rev R).symm.trans (h.rev.ran_of_inverse f),
    (ker_rev R).symm.trans (h.rev.ker_of_inverse f')⟩,
    h.rev, (dom_rev R).trans (h.ran_of_inverse e'), (mulVal_rev R).trans (h.ker_of_inverse e)⟩

end Cut

/-! ## Zero morphism -/

namespace Ivl

open Cut
variable (I J)

@[simp] theorem dom_zero : (I.zero J).dom = I.hi := dom_prod ..
@[simp] theorem ker_zero : (I.zero J).ker = I.hi := ker_prod ..
@[simp] theorem ran_zero : (I.zero J).ran = J.lo := ran_prod ..
@[simp] theorem mulVal_zero : (I.zero J).mulVal = J.lo := mulVal_prod ..
@[simp] theorem image_zero (X) : (I.zero J).image X = J.lo := image_prod ..

theorem rel_zero : (I.zero J).Rel I J :=
  ⟨prod_mono I.le le_rfl, prod_mono le_rfl J.le⟩

theorem hom_zero : (I.zero J).Hom I J := ⟨I.rel_zero J, I.dom_zero J, I.mulVal_zero J⟩

end Ivl

namespace Cut.Hom

theorem seq_zero (h : R.Hom I J) (K : Ivl S) : R ≫ₖ J.zero K = I.zero K := by
  rw [Ivl.zero, Ivl.zero, seq_prod, h.rel.rev.image_hi, ran_rev, h.dom]

theorem zero_seq (h : R.Hom I J) (K : Ivl S) : K.zero I ≫ₖ R = K.zero J := by
  rw [Ivl.zero, Ivl.zero, prod_seq, h.image_lo]

theorem eq_zero_of_ran_le (h : R.Hom I J) (r : R.ran ≤ J.lo) : R = I.zero J :=
  h.eq_of_le (I.hom_zero J) (le_prod.mpr ⟨h.rel.dom_le, r⟩)

theorem eq_zero_of_le_ker (h : R.Hom I J) (k : I.hi ≤ R.ker) : R = I.zero J :=
  ((I.hom_zero J).eq_of_le h (prod_le.mpr ⟨k, h.rel.lo_le_mulVal⟩)).symm

end Cut.Hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
