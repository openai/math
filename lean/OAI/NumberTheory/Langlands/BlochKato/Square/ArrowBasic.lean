module

public import OAI.NumberTheory.Langlands.PostBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal

/-!
# Packet arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}

theorem Arrow.rel (ha : Arrow A P Q a) : a.Rel (P.box A) (Q.box A) := ha.hom.rel

theorem Epic.epic (ha : Epic A P Q a) : a.Epic (P.box A) (Q.box A) :=
  ⟨ha.hom,ha.ran⟩

theorem Twin.iso (ha : Twin A P Q a) : a.Iso (P.box A) (Q.box A) :=
  ⟨ha.hom,ha.rev_arrow.hom⟩

theorem Twin.epic (ha : Twin A P Q a) : Epic A P Q a :=
  ⟨ha.toArrow,ha.iso.ran⟩

theorem Twin.rev (ha : Twin A P Q a) : Twin A Q P a.rev :=
  ⟨ha.rev_arrow,by rw [Cut.rev_rev]; exact ha.toArrow⟩

theorem Arrow.seq (ha : Arrow A P Q a) (hb : Arrow A Q R b) :
    Arrow A P R (a ≫ₖ b) :=
  ⟨ha.hom.seq hb.hom,fun i X => by
    rw [Cut.image_seq]
    exact (Cut.image_mono_right (ha.slot ..)).trans (hb.slot ..)⟩

theorem Epic.seq (ha : Epic A P Q a) (hb : Epic A Q R b) :
    Epic A P R (a ≫ₖ b) :=
  ⟨ha.toArrow.seq hb.toArrow,(ha.epic.seq hb.epic).ran⟩

theorem Twin.seq (ha : Twin A P Q a) (hb : Twin A Q R b) :
    Twin A P R (a ≫ₖ b) :=
  ⟨ha.toArrow.seq hb.toArrow, by rw [Cut.rev_seq]; exact hb.rev_arrow.seq ha.rev_arrow⟩

abbrev Post.proj (P : Post G ι) (A : Slots G ι S) (F : Packets G ι) :=
  ((P.cut F).box A).ident

theorem Post.ker_proj (P : Post G ι) (A : Slots G ι S) (F) :
    (P.proj A F).ker = P.kernel A F := Ivl.ker_ident _

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable (h : A.Seams)
include h

theorem Arrow.kernel (ha : Arrow A P Q a) (F) :
    a.image (P.kernel A F) ≤ Q.kernel A F := by
  rw [P.kernel_sup_eq h,Q.kernel_sup_eq h, ha.hom.image_sup (P.has_slot h ..)]
  exact sup_le_sup (ha.slot ..) (ha.slot ..)

theorem Twin.kernel_eq (ha : Twin A P Q a) (F) :
    a.image (P.kernel A F) = Q.kernel A F := by
  refine le_antisymm (ha.kernel h _) ?_
  nth_rw 1 [← ha.iso.image_rev_image (Q.has_kernel h F)]
  exact Cut.image_mono_right (ha.rev_arrow.kernel h F)

theorem Twin.slot_eq (ha : Twin A P Q a) (i X) :
    a.image (P.slot A i X) = Q.slot A i X := by
  rw [← P.kernel_single h,ha.kernel_eq h,Q.kernel_single h]

theorem Arrow.smul (ha : Arrow A P Q a) (g : Sym) :
    Arrow A (g • P) (g • Q) (g • a) where
  hom := by rw [← P.smul_box h, ← Q.smul_box h]; exact ha.hom.smul g
  slot i X := by rw [← P.smul_slot h, ← Q.smul_slot h, ← Cut.smul_image]; exact Cut.smul_mono g (ha.slot ..)

theorem Epic.smul (ha : Epic A P Q a) (g : Sym) :
    Epic A (g • P) (g • Q) (g • a) :=
  ⟨ha.toArrow.smul h g, by rw [← Q.smul_box h, ← Cut.smul_ran,ha.ran]; rfl⟩

theorem Twin.smul (ha : Twin A P Q a) (g : Sym) :
    Twin A (g • P) (g • Q) (g • a) :=
  ⟨ha.toArrow.smul h g, by rw [← Cut.smul_rev]; exact ha.rev_arrow.smul h g⟩

theorem twin_of_iso (ha : a.Iso (P.box A) (Q.box A))
    (slot : ∀ i X, a.image (P.slot A i X) = Q.slot A i X) :
    Twin A P Q a :=
  ⟨⟨ha.hom,fun i X => (slot i X).le⟩,
    ha.rev.hom,fun i X => by rw [← slot,ha.rev_image_image (P.has_slot h ..)]⟩

theorem Epic.twin (ha : Epic A P Q a) (e : P.w = Q.w) : Twin A P Q a := by
  have e' : (P.box A).rk = (Q.box A).rk := by rw [Post.rk_box P h, Post.rk_box Q h, e]
  have hi := ha.hom.iso_of_epi ha.ran e'.le
  refine twin_of_iso h hi fun i X => ?_
  refine (Q.box A).eq_of_le_of_size_ge (ha.slot ..) ?_
  rw [hi.size_image (P.has_slot h ..), P.size_slot h,Q.size_slot h,e]

namespace Post
variable (P)

theorem twin_ident : Twin A P P (P.box A).ident :=
  twin_of_iso h (P.box A).iso_ident fun _ _ => (P.has_slot h ..).image_ident

theorem isQuot (F) : ((P.cut F).box A).IsQuot (P.box A) :=
  ⟨(P.has_kernel h F).1,rfl⟩

theorem image_proj (F) {x} (hx : (P.box A).Has x) :
    (P.proj A F).image x = x ⊔ P.kernel A F := by
  rw [proj,Ivl.image_ident]
  exact (P.isQuot h F).clamp hx

theorem slot_cut (F i X) : (P.cut F).slot A i X = P.kernel A (F + Pi.single i X) := by
  rw [← (P.cut F).kernel_single h, kernel_cut]

theorem epic_proj (F) : Epic A P (P.cut F) (P.proj A F) where
  hom := (P.isQuot h F).proj
  ran := Ivl.ran_ident _
  slot i X := by
    rw [image_proj P h F (P.has_slot h ..),slot_cut P h, ← kernel_single P h]
    exact sup_le (P.kernel_mono h le_add_self) (P.kernel_mono h le_self_add)

end Post

theorem image_restrict (F) (x) (hx : (Q.box A).Has (a.image x)) :
    (restrict A Q a F).image x = a.image x ⊔ Q.kernel A F := by
  rw [restrict,Cut.image_seq]
  exact Q.image_proj h F hx

omit h [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem ker_restrict (F) : (restrict A Q a F).ker = a.rev.image (Q.kernel A F) := by
  rw [restrict,Cut.ker_seq,Ivl.ker_ident]; rfl

theorem Arrow.cut (ha : Arrow A P Q a) (F) :
    Arrow A (P.cut F) (Q.cut F) (restrict A Q a F) where
  hom := by
    have hm := ha.hom.seq (Q.epic_proj h F).hom
    refine ⟨Cut.Rel.mk hm.rel.dom_le hm.rel.ran_le ?_ hm.rel.lo_le_mulVal,hm.dom,hm.mulVal⟩
    rw [ker_restrict]
    exact (ha.hom.image_le_iff (P.has_kernel h F) (Q.has_kernel h F)).mp (ha.kernel h F)
  slot i X := by
    rw [image_restrict h _ _ (ha.rel.has_image _),P.slot_cut h,Q.slot_cut h]
    exact sup_le (ha.kernel h _) (Q.kernel_mono h le_self_add)

theorem Epic.cut (ha : Epic A P Q a) (F) :
    Epic A (P.cut F) (Q.cut F) (restrict A Q a F) :=
  ⟨ha.toArrow.cut h _, (ha.seq (Q.epic_proj h F)).ran⟩

theorem Twin.cut (ha : Twin A P Q a) (F) :
    Twin A (P.cut F) (Q.cut F) (restrict A Q a F) := by
  have hp := ha.epic.cut h F
  have hk : (restrict A Q a F).ker = ((P.cut F).box A).lo := by
    rw [ker_restrict,ha.rev.kernel_eq h]
    rfl
  refine twin_of_iso h (hp.hom.iso hk hp.ran) fun i X => ?_
  rw [image_restrict h _ _ (ha.rel.has_image _),P.slot_cut h,Q.slot_cut h,ha.kernel_eq h]
  exact sup_eq_left.mpr (Q.kernel_mono h le_self_add)

theorem Arrow.sq (ha : Arrow A P Q a) (F) :
    Cut.Sq a (P.proj A F) (Q.proj A F) (restrict A Q a F) :=
  (ha.cut h F).rel.ident_seq.symm

end OAI.NumberTheory.Langlands.BlochKato.Square
