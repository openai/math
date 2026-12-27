module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# Subobject description of tags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace Child

abbrev tuple {P : Child → Sort*} (ak : P k) (ab : P b) (af : P f) :
    ∀ i, P i
  | .k => ak
  | .b => ab
  | .f => af

end Child
namespace FTag

variable {D : Type*} [Category* D] [Abelian D] {x y z w : D}
open Subobject

abbrev ks (t : FTag x) : Subobject x := Subobject.mk t.ka
abbrev bs (t : FTag x) : Subobject x := Subobject.mk t.ba

lemma ks_le_bs (t : FTag x) : t.ks ≤ t.bs :=
  mk_le_mk_of_comm t.kb rfl

lemma ks_factors (t : FTag x) (g : z ⟶ x) :
    t.ks.Factors g ↔ ∃ h, h ≫ t.ka = g := mk_factors_iff ..

lemma bs_factors (t : FTag x) (g : z ⟶ x) :
    t.bs.Factors g ↔ ∃ h, h ≫ t.ba = g := mk_factors_iff ..

lemma maps_iff (t : FTag x) (u : FTag y) (g : x ⟶ y) :
    t.Maps u g ↔ MapsTo g t.ks u.ks ∧ MapsTo g t.bs u.bs := by
  unfold MapsTo
  rw [show t.ks = imageSubobject t.ka from (imageSubobject_mono _).symm,
    show t.bs = imageSubobject t.ba from (imageSubobject_mono _).symm,
    ← image_comp, ← image_comp, image_le_iff, image_le_iff,
    ks_factors, bs_factors]
  exact Maps.iff_factors

variable {t : FTag x} {u : FTag y} {v : FTag z} {g : x ⟶ y}

lemma Maps.ks (h : t.Maps u g) : MapsTo g t.ks u.ks := ((maps_iff ..).mp h).1
lemma Maps.bs (h : t.Maps u g) : MapsTo g t.bs u.bs := ((maps_iff ..).mp h).2

/-- Construct from successive monos. -/
abbrev pair (i : z ⟶ w) (j : w ⟶ x) [Mono i] [Mono j] : FTag x where
  child := Child.tuple z w (cokernel i)
  kb := i
  ba := j
  bf := cokernel.π i
  ses := IsSES.cokernel _
  mono := inferInstance

section
variable {K B : Subobject x} {K' B' : Subobject y}
    (h : K ≤ B) (h' : K' ≤ B')

abbrev ofSubs : FTag x where
  child := Child.tuple K B (grade K B)
  kb := ofLE _ _ h
  ba := B.arrow
  bf := gradeπ K B
  ses := (gradeSC_shortExact h).ses
  mono := inferInstance

lemma ofSubs_ka : (ofSubs h).ka = K.arrow := ofLE_arrow ..

lemma ofSubs_ks : (ofSubs h).ks = K := by
  refine (mk_eq_mk_of_comm _ _ (Iso.refl _) ?_).trans (mk_arrow K)
  exact (Category.id_comp _).trans (ofSubs_ka h).symm

lemma ofSubs_bs : (ofSubs h).bs = B := mk_arrow _

lemma ofSubs_relates (hk : K.push g ≤ K') (hb : B.push g ≤ B') :
    (ofSubs h).Relates (ofSubs h') g (Child.tuple (subRestrict g hk)
      (subRestrict g hb) (gradeMap g hk hb)) where
  ba := subRestrict_arrow ..
  bf := gradeπ_gradeMap ..
  kb := by
    change ofLE _ _ h ≫ subRestrict g hb = subRestrict g hk ≫ ofLE _ _ h'
    rw [← cancel_mono B'.arrow,Category.assoc,subRestrict_arrow,ofLE_arrow_assoc,
      Category.assoc,ofLE_arrow,subRestrict_arrow]
end

open scoped ZeroObject

/-- No k. -/
abbrev single (j : z ⟶ x) [Mono j] : FTag x where
  child := Child.tuple 0 z z
  kb := 0
  ba := j
  bf := 𝟙 _
  ses := by
    refine ⟨⟨zero_comp,?_⟩,?_,?_⟩
    · rw [ShortComplex.exact_iff_mono _ rfl]; exact inferInstanceAs (Mono (𝟙 z))
    · exact (isZero_zero D).mono _
    · exact inferInstanceAs (Epi (𝟙 z))
  mono := inferInstance

lemma single_relates {j : z ⟶ x} {j' : w ⟶ y} [Mono j] [Mono j'] {b : z ⟶ w}
    (h : b ≫ j' = j ≫ g) :
    (single j).Relates (single j') g (Child.tuple 0 b b) :=
  ⟨(zero_comp).trans (zero_comp).symm,h,(Category.id_comp _).trans (Category.comp_id _).symm⟩

namespace Relates
variable {d : ∀ p, t.child p ⟶ u.child p}
    {g' : y ⟶ z} {d' : ∀ p, u.child p ⟶ v.child p}
    (r : t.Relates u g d) (s : u.Relates v g' d')

include r s

lemma isSES_k (hb : IsSES (d .b) (d' .b)) (hf : IsSES (d .f) (d' .f)) :
    IsSES (d .k) (d' .k) :=
  t.ses.nine_left u.ses v.ses hb hf r.kb r.bf s.kb s.bf

lemma isSES_f (hk : IsSES (d .k) (d' .k)) (hb : IsSES (d .b) (d' .b)) :
    IsSES (d .f) (d' .f) :=
  t.ses.nine_right u.ses v.ses hk hb r.kb r.bf s.kb s.bf

lemma isSES_b (zero : g ≫ g' = 0) (hk : IsSES (d .k) (d' .k)) (hf : IsSES (d .f) (d' .f)) :
    IsSES (d .b) (d' .b) :=
  t.ses.nine_mid u.ses v.ses hk hf ((r.comp s).unique (.zero ..) zero .b)
    r.kb r.bf s.kb s.bf

lemma child_isSES (hk : IsSES (d .k) (d' .k)) (hb : IsSES (d .b) (d' .b)) :
    ∀ p, IsSES (d p) (d' p)
  | .k => hk
  | .b => hb
  | .f => r.isSES_f s hk hb

omit s

lemma mono_k [Mono g] : Mono (d .k) :=
  mono_of_mono_fac r.ka

lemma mono_b [Mono g] : Mono (d .b) :=
  mono_of_mono_fac r.ba

lemma epi_f (h : Epi (d .b)) : Epi (d .f) :=
  epi_of_epi_fac r.bf

lemma isIso_child [IsIso g] (hi : u.Maps t (CategoryTheory.inv g)) (p) :
    IsIso (d p) :=
  ⟨hi.child p,
    (r.comp hi.relates).unique (.id _) (IsIso.hom_inv_id _) _,
    (hi.relates.comp r).unique (.id _) (IsIso.inv_hom_id _) _⟩

lemma isIso_f (hk : IsIso (d .k)) (hb : IsIso (d .b)) : IsIso (d .f) := by
  have hz : u.kb ≫ CategoryTheory.inv (d .b) ≫ t.bf = 0 := by
    rw [← cancel_epi (d .k),← r.kb_assoc,IsIso.hom_inv_id_assoc,t.ses.zero,comp_zero]
  refine ⟨u.ses.desc _ hz, ?_, ?_⟩
  · rw [← cancel_epi t.bf,r.bf_assoc,u.ses.g_desc,IsIso.hom_inv_id_assoc,Category.comp_id]
  · rw [← cancel_epi u.bf,u.ses.g_desc_assoc,Category.assoc,r.bf,IsIso.inv_hom_id_assoc,Category.comp_id]


lemma zero_f_iff : d .f = 0 ↔ MapsTo g t.bs u.ks := by
  unfold MapsTo
  rw [show t.bs = imageSubobject t.ba from (imageSubobject_mono _).symm,
    ← image_comp,image_le_iff,u.ks_factors,← r.ba,
    ← cancel_epi t.bf,r.bf,comp_zero]
  constructor
  · intro h
    exact ⟨u.ses.lift _ h,by rw [← u.kb_ba,u.ses.lift_f_assoc]⟩
  rintro ⟨i,hi⟩
  have e : i ≫ u.kb = d .b := (cancel_mono u.ba).mp (by rw [Category.assoc,u.kb_ba,hi])
  rw [← e,Category.assoc,u.ses.zero,comp_zero]

end Relates

lemma isZero_k_iff (t : FTag x) : IsZero t.k ↔ t.ks = ⊥ := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono t.ka, Category.id_comp, zero_comp,
    ← image_eq_bot_iff, imageSubobject_mono]

lemma isIso_ba_iff (t : FTag x) : IsIso t.ba ↔ t.bs = ⊤ := by
  rw [show t.bs = imageSubobject t.ba from (imageSubobject_mono _).symm,image_eq_top_iff]
  exact ⟨fun _ => inferInstance,fun _ => isIso_of_mono_of_epi _⟩

lemma isIso_bf_iff (t : FTag x) : IsIso t.bf ↔ IsZero t.k := t.ses.isIso_g_iff

lemma isZero_f_iff (t : FTag x) : IsZero t.f ↔ t.bs ≤ t.ks :=
  (IsZero.iff_id_eq_zero _).trans ((Relates.id t).zero_f_iff.trans MapsTo.id_iff)


end FTag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
