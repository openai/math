module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Restriction basics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

section
variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
lemma MP.disjoint_single {F : MP G ι} {i} (hi : i ∉ F.support) (f : Profile G) :
    Disjoint F (Finsupp.single i f) := by
  apply disjoint_iff.mpr
  apply Finsupp.ext
  intro j
  change F j ⊓ Finsupp.single i f j = ⊥
  by_cases e : i = j
  · subst j; rw [Finsupp.notMem_support_iff.mp hi]; exact bot_inf_eq _
  · rw [Finsupp.single_eq_of_ne' e]; exact inf_bot_eq _
end

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

section

variable {S : PP Mat} (A : Slots G ι S) (P : Chart G ι) (F : MP G ι)

@[simp] lemma ker_proj : (A.proj P F).ker = A.slot P F :=
  Ivl.ker_ident _

@[simp] lemma ran_proj : (A.proj P F).ran = (A.obj P).hi :=
  Ivl.ran_ident _

@[simp] lemma proj_zero : A.proj P 0 = (A.obj P).ident := by rw [proj,Chart.cut_zero]

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : UnitPP ℝ} {A : Slots G ι S} {P Q R : Chart G ι} {a b : Cut S}

namespace MDS

variable (h : A.MDS)
include h

lemma isQuot (P F) : (A.obj (P.cut F)).IsQuot (A.obj P) :=
  ⟨(h.has_slot P F).1,rfl⟩

lemma epic_proj (P F) : (A.proj P F).Epic (A.obj P) (A.obj (P.cut F)) :=
  ⟨(h.isQuot P F).proj, Ivl.ran_ident _⟩

lemma image_proj (F) {x} (hx : (A.obj P).Has x) :
    (A.proj P F).image x = x ⊔ A.slot P F :=
  (Ivl.image_ident ..).trans ((h.isQuot P F).clamp hx)

lemma proj_slot (P F X) :
    (A.proj P F).image (A.slot P X) = A.slot (P.cut F) (X - F) := by
  rw [h.image_proj F (h.has_slot ..),A.slot_cut,add_comm F,MP.sub_add_eq_sup,h.slot_sup]

lemma proj_slot_add (P F X) :
    (A.proj P F).image (A.slot P (F + X)) = A.slot (P.cut F) X := by
  rw [← A.slot_cut]
  exact (h.has_slot _ X).image_ident

lemma proj_slot_of_disjoint (P) {F X} (e : Disjoint F X) :
    (A.proj P F).image (A.slot P X) = A.slot (P.cut F) X := by
  rw [h.image_proj F (h.has_slot ..),A.slot_cut,h.slot_add _ e,sup_comm]

lemma horizontal_proj (P F) :
    A.Horizontal P (P.cut F) (A.proj P F) where
  hom := (h.epic_proj ..).hom
  slot_le X := by rw [h.proj_slot]; exact h.slot_mono _ tsub_le_self

lemma proj_seq (P F X) :
    A.proj P F ≫ₖ A.proj (P.cut F) X = A.proj P (F + X) := by
  unfold proj
  rw [(h.isQuot _ _).within.ident_seq,P.cut_cut]

lemma hiso_ident (P) : A.HIso P P (A.obj P).ident :=
  hiso_ident_of_has (h.has_slot _)

lemma hiso_of_iso (ha : A.Horizontal P Q a) (hi : a.Iso (A.obj P) (A.obj Q)) :
    A.HIso P Q a := by
  refine ⟨ha,hi.rev_hom,fun X => ?_⟩
  have hr := hi.rk_eq
  rw [h.rk_obj,h.rk_obj] at hr
  have e : a.image (A.slot P X) = A.slot Q X := by
    apply Ivl.eq_of_le_of_size_ge (I := A.obj Q) (ha.slot_le X)
    rw [hi.size_image (h.has_slot ..), h.size_slot, h.size_slot, hr]
  rw [← e, hi.rev_image_image (h.has_slot ..)]

lemma horizontal_deflate (e : ∀ X, A.slot P X = A.slot Q X)
    (t : (A.obj P).hi = (A.obj Q).hi) : A.HIso P Q (A.obj P).ident := by
  have he : A.obj P = A.obj Q := Ivl.ext (by rw [← A.slot_zero,← A.slot_zero,e]) t
  have hi : (A.obj P).ident.Iso (A.obj P) (A.obj Q) := by rw [← he]; exact Ivl.iso_ident _
  refine h.hiso_of_iso ⟨hi.hom, fun X => ?_⟩ hi
  rw [(h.has_slot P X).image_ident,e]

lemma arrow_refl (ha : A.Horizontal P Q a) : A.ArrowIso P Q a P Q a :=
  ⟨_, _, h.hiso_ident _, h.hiso_ident _, by rw [ha.hom.rel.ident_seq, ha.hom.rel.seq_ident]⟩

end MDS

namespace Good

lemma epic (ha : A.Good P Q a) (h : A.MDS) : a.Epic (A.obj P) (A.obj Q) := by
  obtain ⟨i,hi⟩ := ha.infinite.nonempty
  obtain ⟨f,hf⟩ := exists_profile_mass G (le_max_right Q.width 0)
  refine ⟨ha.hom, le_antisymm ha.hom.rel.ran_le ?_⟩
  have e : A.slot Q (Finsupp.single i f) = (A.obj Q).hi := (h.slot_full _).mpr (by
    rw [MP.mass_single,hf]
    exact le_max_left ..)
  rw [← e, ← (show A.OntoAt P Q a i from hi) f]
  exact Cut.image_le_ran ..

lemma hiso (ha : A.Good P Q a) (h : A.MDS) (hp : P.width ≤ Q.width) :
    A.HIso P Q a := by
  apply h.hiso_of_iso ha.horizontal
  apply ha.hom.iso_of_epi (ha.epic h).ran
  rw [h.rk_obj,h.rk_obj]
  exact max_le_max hp le_rfl

end Good

namespace Horizontal

variable (ha : A.Horizontal P Q a) (h : A.MDS)
include ha h

lemma res (F) : A.Horizontal (P.cut F) (Q.cut F) (A.res Q F a) where
  hom := by
    have hf := ha.hom.fits_quot (h.isQuot P F) (h.isQuot Q F) (ha.slot_le F)
    have hh := hf.hom_wrap
    rw [hf.wrap_eq_seq_ident ha.hom.rel.dom_le] at hh
    exact hh
  slot_le X := by
    rw [Slots.res,Cut.image_seq,A.slot_cut]
    exact (Cut.image_mono_right (ha.slot_le _)).trans (h.proj_slot_add ..).le

lemma proj_res (F) : A.proj P F ≫ₖ A.res Q F a = a ≫ₖ A.proj Q F :=
  (ha.res h F).hom.rel.ident_seq

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] h in
lemma res_zero : A.res Q 0 a = a := by rw [Slots.res,A.proj_zero,ha.hom.rel.seq_ident]


lemma res_epic (he : a.Epic (A.obj P) (A.obj Q)) (F) :
    (A.res Q F a).Epic (A.obj (P.cut F)) (A.obj (Q.cut F)) :=
  ⟨(ha.res h F).hom, (he.seq (h.epic_proj ..)).ran⟩

end Horizontal

namespace MDS

variable (h : A.MDS)
include h

lemma res_ident (P F) : A.res P F (A.obj P).ident = (A.obj (P.cut F)).ident :=
  (h.isQuot P F).within.ident_seq

lemma res_seq (hb : A.Horizontal Q R b) (F) :
    A.res R F (a ≫ₖ b) = A.res Q F a ≫ₖ A.res R F b := by
  rw [Slots.res,Slots.res,Cut.seq_assoc,Cut.seq_assoc,hb.proj_res h F]

lemma res_square {T} {u v b} (hb : A.Horizontal R T b) (hv : A.Horizontal Q T v)
    (e : a ≫ₖ v = u ≫ₖ b) (F) :
    A.res Q F a ≫ₖ A.res T F v = A.res R F u ≫ₖ A.res T F b := by
  rw [← h.res_seq hv,← h.res_seq hb,e]

lemma res_res (Q F X) (a) :
    A.res (Q.cut F) X (A.res Q F a) = A.res Q (F + X) a := by
  simp only [Slots.res,Cut.seq_assoc,h.proj_seq]

lemma res_proj (P F X) :
    A.res (P.cut X) F (A.proj P X) = A.proj (P.cut F) X := by
  rw [Slots.res,h.proj_seq,proj,proj,Chart.cut_cut,add_comm X]

end MDS

lemma HIso.res (ha : A.HIso P Q a) (h : A.MDS) (F) :
    A.HIso (P.cut F) (Q.cut F) (A.res Q F a) := by
  have hh := ha.horizontal.res h F
  refine h.hiso_of_iso hh (hh.hom.rel.iso_of_inverse (T := A.res P F a.rev) ?_ ?_)
  · rw [← h.res_seq ha.rev_horizontal, ha.iso.seq_rev,h.res_ident]
  · rw [← h.res_seq ha.horizontal, ha.iso.rev_seq_self,h.res_ident]

lemma ArrowIso.res {T} (hab : A.ArrowIso P Q a R T b) (h : A.MDS) (hb : A.Horizontal R T b) (F) :
    A.ArrowIso (P.cut F) (Q.cut F) (A.res Q F a) (R.cut F) (T.cut F) (A.res T F b) := by
  obtain ⟨u,v,hu,hv,e⟩ := hab
  exact ⟨_,_,hu.res h F,hv.res h F,h.res_square hb hv.horizontal e F⟩


lemma MDS.ontoAt_proj (h : A.MDS) (P) {F : MP G ι} {i} (hi : i ∉ F.support) :
    A.OntoAt P (P.cut F) (A.proj P F) i :=
  fun f => h.proj_slot_of_disjoint P (MP.disjoint_single hi f)

lemma MDS.good_proj [Infinite ι] (h : A.MDS) (P F) : A.Good P (P.cut F) (A.proj P F) :=
  ⟨h.horizontal_proj .., (Set.infinite_univ.sdiff F.support.finite_toSet).mono
    fun _ hi => h.ontoAt_proj _ hi.2⟩

lemma OntoAt.res {i} (hai : A.OntoAt P Q a i) (ha : A.Horizontal P Q a) (h : A.MDS)
    {F : MP G ι} (hi : i ∉ F.support) :
    A.OntoAt (P.cut F) (Q.cut F) (A.res Q F a) i := by
  apply OntoAt.right _ (h.horizontal_proj ..) (ha.res h F)
  rw [ha.proj_res h]
  exact hai.seq (h.ontoAt_proj _ hi)


lemma Good.res (ha : A.Good P Q a) (h : A.MDS) (F) :
    A.Good (P.cut F) (Q.cut F) (A.res Q F a) :=
  ⟨ha.horizontal.res h F, (ha.infinite.sdiff F.support.finite_toSet).mono
    fun _ hi => OntoAt.res hi.1 ha.horizontal h hi.2⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
