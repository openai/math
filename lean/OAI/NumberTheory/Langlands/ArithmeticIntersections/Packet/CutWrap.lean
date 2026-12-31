module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom

/-!
# Restriction to subquotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
variable {S : PP Mat} {I J K : Ivl S} {R T X Y : Cut S}

namespace Ivl

/-- I is a subquotient of J. -/
structure Within (I J : Ivl S) : Prop where
  lo_le : J.lo ≤ I.lo
  hi_le : I.hi ≤ J.hi

/-- I is a subobject of J. `I.ident` serves as inclusion. -/
structure IsSub (I J : Ivl S) : Prop where
  lo_eq : I.lo = J.lo
  hi_le : I.hi ≤ J.hi

/-- I is a quotient of J. `I.ident` serves as projection from J. -/
structure IsQuot (I J : Ivl S) : Prop where
  lo_le : J.lo ≤ I.lo
  hi_eq : I.hi = J.hi

@[refl] theorem Within.refl (I : Ivl S) : I.Within I := ⟨le_rfl, le_rfl⟩

theorem Within.trans (i : I.Within J) (j : J.Within K) : I.Within K :=
  ⟨j.lo_le.trans i.lo_le, i.hi_le.trans j.hi_le⟩

@[refl] theorem IsSub.refl (I : Ivl S) : I.IsSub I := ⟨rfl, le_rfl⟩

theorem IsSub.trans (i : I.IsSub J) (j : J.IsSub K) : I.IsSub K :=
  ⟨i.lo_eq.trans j.lo_eq, i.hi_le.trans j.hi_le⟩

@[refl] theorem IsQuot.refl (I : Ivl S) : I.IsQuot I := ⟨le_rfl, rfl⟩

theorem IsQuot.trans (i : I.IsQuot J) (j : J.IsQuot K) : I.IsQuot K :=
  ⟨j.lo_le.trans i.lo_le, i.hi_eq.trans j.hi_eq⟩

theorem IsSub.within (i : I.IsSub J) : I.Within J := ⟨i.lo_eq.ge, i.hi_le⟩

theorem IsQuot.within (i : I.IsQuot J) : I.Within J := ⟨i.lo_le, i.hi_eq.le⟩

theorem isSub_sub (I : Ivl S) (X) : (I.sub X).IsSub I := ⟨rfl, (I.has_clamp X).2⟩

theorem isQuot_quot (I : Ivl S) (X) : (I.quot X).IsQuot I := ⟨(I.has_clamp X).1, rfl⟩

theorem Within.has (i : I.Within J) (h : I.Has X) : J.Has X :=
  ⟨i.lo_le.trans h.1, h.2.trans i.hi_le⟩

theorem Within.has_lo (i : I.Within J) : J.Has I.lo := i.has I.has_lo

theorem Within.has_hi (i : I.Within J) : J.Has I.hi := i.has I.has_hi

theorem Has.sub_hi (h : I.Has X) : (I.sub X).hi = X := h.clamp_eq

theorem Has.quot_lo (h : I.Has X) : (I.quot X).lo = X := h.clamp_eq

theorem clamp_alt (I : Ivl S) (X : Cut S) : I.clamp X = (I.lo ⊔ X) ⊓ I.hi := by
  rw [sup_inf_assoc_of_le _ I.le, clamp, sup_comm]

theorem Within.clamp_clamp (i : I.Within J) (X : Cut S) : I.clamp (J.clamp X) = I.clamp X := by
  rw [clamp_alt, clamp]
  rw [sup_comm (X ⊓ _) J.lo, ← sup_assoc, sup_of_le_left i.lo_le,
    sup_inf_assoc_of_le _ I.le, inf_assoc, inf_of_le_right i.hi_le, clamp, sup_comm]

theorem Within.prod {I' J' : Ivl S} (i : I'.Within I) (j : J'.Within J) :
    (I'.prod J').Within (I.prod J) :=
  ⟨Cut.prod_mono i.lo_le j.lo_le, Cut.prod_mono i.hi_le j.hi_le⟩

/-- The inclusion into a larger object with the same denominator. -/
theorem IsSub.incl (i : I.IsSub J) : I.ident.Hom I J where
  rel := (Within.prod (Within.refl _) i.within).has I.rel_ident
  dom := I.dom_ident
  mulVal := I.mulVal_ident.trans i.lo_eq

/-- The projection from a larger object with the same numerator. -/
theorem IsQuot.proj (i : I.IsQuot J) : I.ident.Hom J I where
  rel := (Within.prod i.within (Within.refl _)).has I.rel_ident
  dom := I.dom_ident.trans i.hi_eq
  mulVal := I.mulVal_ident

theorem IsSub.clamp (i : I.IsSub J) (h : J.Has X) : I.clamp X = X ⊓ I.hi := by
  rw [clamp_alt, sup_of_le_right (i.lo_eq.le.trans h.1)]

theorem IsQuot.clamp (i : I.IsQuot J) (h : J.Has X) : I.clamp X = X ⊔ I.lo := by
  rw [Ivl.clamp, inf_of_le_left (h.2.trans i.hi_eq.ge)]

theorem Within.ident_seq (i : I.Within J) : J.ident ≫ₖ I.ident = I.ident :=
  Cut.ident_seq (by rw [dom_ident]; exact i.hi_le) (by rw [ker_ident]; exact i.lo_le)

theorem Within.seq_ident (i : I.Within J) : I.ident ≫ₖ J.ident = I.ident :=
  Cut.seq_ident (by rw [ran_ident]; exact i.hi_le) (by rw [mulVal_ident]; exact i.lo_le)

end Ivl

namespace Cut

/-- Relation induced between subquotients. `Fits` is sufficient for a morphism. -/
def wrap (R : Cut S) (I J : Ivl S) : Cut S :=
  (I.prod J).clamp R

theorem rel_wrap (R : Cut S) (I J : Ivl S) : (R.wrap I J).Rel I J := (I.prod J).has_clamp _

theorem Rel.wrap_eq (h : R.Rel I J) : R.wrap I J = R := Ivl.Has.clamp_eq h

theorem wrap_wrap {I' J' : Ivl S} (i : I'.Within I) (j : J'.Within J) (R : Cut S) :
    (R.wrap I J).wrap I' J' = R.wrap I' J' :=
  (i.prod j).clamp_clamp _

theorem rev_wrap (R : Cut S) (I J : Ivl S) : (R.wrap I J).rev = R.rev.wrap J I := by
  simp only [wrap, Ivl.clamp, Ivl.prod_hi, Ivl.prod_lo, rev_sup, rev_inf, rev_prod]

theorem wrap_eq (R : Cut S) (I J : Ivl S) :
    R.wrap I J = I.ident ≫ₖ R ≫ₖ J.ident := by
  refine ext_pair fun x y => ?_
  rw [pair_mem_seq]
  simp only [pair_mem_seq, Ivl.pair_mem_ident]
  constructor
  · rintro ⟨p, ⟨h, h₁⟩, q, h₂, e⟩
    cases p using pair_induction
    cases q using pair_induction
    rw [pair_add_pair, pair_inj] at e
    rw [Ivl.prod_hi, pair_mem_prod] at h₁
    rw [Ivl.prod_lo, pair_mem_prod] at h₂
    rcases e with ⟨rfl, rfl⟩

    exact ⟨_, ⟨add_mem h₁.1 (I.le h₂.1), by rw [add_sub_cancel_left]; exact h₂.1⟩, _,
      h, h₁.2, by rw [← neg_sub, add_sub_cancel_left]; exact neg_mem h₂.2⟩
  · rintro ⟨x', ⟨hx, hx'⟩, y', h, hy, hy'⟩
    have hx'' : x' ∈ I.hi := by
      simpa only [sub_sub_cancel] using sub_mem hx (I.le hx')
    exact ⟨_, ⟨h, pair_mem_prod.mpr ⟨hx'', hy⟩⟩, pair (x-x') (y-y'),
      pair_mem_prod.mpr ⟨hx', by rw [← neg_sub]; exact neg_mem hy'⟩,
      by rw [pair_add_pair, add_sub_cancel, add_sub_cancel]⟩

/-- A relation is compatible with two subquotients: its domain
includes the source numerator, and it respects numerators and denominators. -/
structure Fits (R : Cut S) (I J : Ivl S) : Prop where
  hi_le_dom : I.hi ≤ R.dom
  image_hi_le : R.image I.hi ≤ J.hi
  image_lo_le : R.image I.lo ≤ J.lo

theorem Hom.fits (h : R.Hom I J) : R.Fits I J :=
  ⟨h.dom.ge, (h.rel.has_image _).2, h.image_lo.le⟩

theorem Fits.seq (h : R.Fits I J) (g : T.Fits J K) : (R ≫ₖ T).Fits I K where
  hi_le_dom := by
    intro x hx
    obtain ⟨y, hy⟩ := h.hi_le_dom hx
    obtain ⟨z, hz⟩ := g.hi_le_dom (h.image_hi_le ⟨x, hx, hy⟩)
    exact ⟨z, y, hy, hz⟩

  image_hi_le := by
    rw [image_seq]
    exact (image_mono_right h.image_hi_le).trans g.image_hi_le
  image_lo_le := by
    rw [image_seq]
    exact (image_mono_right h.image_lo_le).trans g.image_lo_le

namespace Fits

variable (h : R.Fits I J)
include h

theorem image_wrap (hx : I.Has X) : (R.wrap I J).image X = R.image X ⊔ J.lo := by
  rw [wrap_eq, image_seq, image_seq, hx.image_ident, J.image_ident, Ivl.clamp,
    inf_of_le_left ((image_mono_right hx.2).trans h.image_hi_le)]

theorem mem_wrap {x y} (hx : x ∈ I.hi) (hy : pair x y ∈ R) : pair x y ∈ R.wrap I J :=
  mem_sup_left ⟨hy, hx, h.image_hi_le ⟨x, hx, hy⟩⟩

theorem hom_wrap : (R.wrap I J).Hom I J where
  rel := rel_wrap ..
  dom := by
    refine le_antisymm (rel_wrap ..).dom_le ?_
    intro x hx
    obtain ⟨y, hy⟩ := h.hi_le_dom hx
    exact ⟨y, h.mem_wrap hx hy⟩
  mulVal := by
    rw [← (rel_wrap ..).image_lo, h.image_wrap I.has_lo, sup_of_le_right h.image_lo_le]

theorem wrap_eq_of_mem (g : T.Hom I J)
    (e : ∀ ⦃x y⦄, x ∈ I.hi → pair x y ∈ R → pair x y ∈ T) : R.wrap I J = T := by
  refine h.hom_wrap.eq_of_le g (sup_le ?_ g.rel.1)
  rw [le_pair]
  intro x y hxy
  exact e hxy.2.1 hxy.1

theorem wrap_seq (g : T.Fits J K) :
    (R ≫ₖ T).wrap I K = R.wrap I J ≫ₖ T.wrap J K := by
  apply (h.seq g).wrap_eq_of_mem (h.hom_wrap.seq g.hom_wrap)
  rintro x z hx
  rw [pair_mem_seq, pair_mem_seq]
  rintro ⟨y, hy, hz⟩
  exact ⟨y, h.mem_wrap hx hy, g.mem_wrap (h.image_hi_le ⟨x, hx, hy⟩) hz⟩

theorem ran_wrap : (R.wrap I J).ran = R.image I.hi ⊔ J.lo := by
  rw [← (rel_wrap ..).image_hi, h.image_wrap I.has_hi]

theorem ker_wrap : (R.wrap I J).ker = I.hi ⊓ R.rev.image J.lo := by
  have e : I.lo ≤ R.rev.image J.lo := by
    intro x hx
    obtain ⟨y, hy⟩ := h.hi_le_dom (I.le hx)
    exact ⟨y, h.image_lo_le ⟨x, hx, hy⟩, hy⟩
  rw [Cut.wrap_eq, ker_seq, ker_seq, J.ker_ident, I.rev_ident, I.image_ident,
    I.clamp_alt, sup_of_le_right e, inf_comm]

theorem iso_wrap (g : R.rev.Fits J I) : (R.wrap I J).Iso I J :=
  ⟨h.hom_wrap, by rw [rev_wrap]; exact g.hom_wrap⟩

end Fits

theorem Fits.wrap_eq_ident_seq (h : R.Fits I J) (b : J.lo ≤ R.mulVal) :
    R.wrap I J = I.ident ≫ₖ R := by
  rw [wrap_eq, ← seq_assoc]
  apply seq_ident
  · rw [ran_seq, I.ran_ident]; exact h.image_hi_le
  · rw [mulVal_seq]; exact b.trans (mulVal_le_image ..)

theorem Fits.wrap_eq_seq_ident (h : R.Fits I J) (d : R.dom ≤ I.hi) :
    R.wrap I J = R ≫ₖ J.ident := by
  rw [wrap_eq]
  apply ident_seq
  · rw [dom_seq]
    exact (image_le_ran ..).trans ((ran_rev _).le.trans d)
  · rw [ker_seq, J.ker_ident, ← image_le_iff]
    · exact h.image_lo_le
    · exact I.le.trans h.hi_le_dom
    · exact (mulVal_le_image ..).trans h.image_lo_le

theorem Hom.fits_sub {I' J' : Ivl S} (h : R.Hom I J) (i : I'.IsSub I) (j : J'.IsSub J)
    (g : R.image I'.hi ≤ J'.hi) : R.Fits I' J' :=
  ⟨i.hi_le.trans h.dom.ge, g, by rw [i.lo_eq, j.lo_eq, h.image_lo]⟩

theorem Hom.fits_quot {I' J' : Ivl S} (h : R.Hom I J) (i : I'.IsQuot I) (j : J'.IsQuot J)
    (g : R.image I'.lo ≤ J'.lo) : R.Fits I' J' :=
  ⟨i.hi_eq.le.trans h.dom.ge, (h.rel.has_image _).2.trans j.hi_eq.ge, g⟩

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
