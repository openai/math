module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product

/-!
# Subobjects as parts

A subobject is identified by its part, a part closed under the group
operations. At every probe its sections are in bijection with the
subset cut out by this part; no local lifting needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.Probe

universe u
variable {P : BSD.Probe.{u}} {X Y Z : P.RAb} {U : P.C}

namespace BSD.Probe.RAb.Part

theorem image_apply_of_mono (A : X.Part) (f : X ⟶ Y) [Mono f] (y : Y U) :
    A.image f y ↔ ∃ x, A x ∧ f x = y := by
  constructor
  · rw [image_apply]
    intro h
    obtain ⟨x,hx⟩ := X.sheaf.glue (fun a x => A x ∧ f x = Y.res a y)
      (by
        rintro V a x ⟨hx,e⟩ W b
        exact ⟨A.res b hx, by rw [←f.natural, e, Y.res_comp]⟩)
      (fun _ _ _ h k => injective f (h.2.trans k.2.symm)) h
    refine ⟨x, A.of_loc (h.mono ?_), Y.sheaf.sep (h.mono ?_)⟩
    · rintro V a ⟨z,hz⟩; rw [hx _ _ hz]; exact hz.1
    · rintro V a ⟨z,hz⟩; rw [f.natural, hx _ _ hz]; exact hz.2
  · rintro ⟨x,hx,rfl⟩
    exact mem_image f hx

@[simp] theorem preimage_image_of_mono (A : X.Part) (f : X ⟶ Y) [Mono f] :
    (A.image f).preimage f = A := by
  ext
  rw [preimage_apply, image_apply_of_mono]
  simp [app_eq_iff]

@[simp] theorem image_top (f : X ⟶ Y) [Epi f] : (⊤ : X.Part).image f = ⊤ := by
  ext U y
  simpa [image_apply] using loc_surj f y

@[simp] theorem image_preimage_of_epi (A : Y.Part) (f : X ⟶ Y) [Epi f] :
    (A.preimage f).image f = A := by simp [image_preimage]

theorem image_le_image_iff (f : X ⟶ Y) [Mono f] (A B : X.Part) :
    A.image f ≤ B.image f ↔ A ≤ B := by rw [image_le_iff_le_preimage]; simp

theorem preimage_le_preimage_iff (f : X ⟶ Y) [Epi f] (A B : Y.Part) :
    A.preimage f ≤ B.preimage f ↔ A ≤ B := by rw [← image_le_iff_le_preimage]; simp

theorem image_inf (A B : X.Part) (f : X ⟶ Y) [Mono f] :
    (A ⊓ B).image f = A.image f ⊓ B.image f := by
  simpa using image_inf_preimage A (B.image f) f

theorem preimage_add (A B : Y.Part) (f : X ⟶ Y) [Epi f] :
    (A+B).preimage f = A.preimage f + B.preimage f := by
  simpa using preimage_image_add (A.preimage f) B f

end BSD.Probe.RAb.Part

namespace BSD.Probe.RAb

theorem lift_mono_exists (i : Y ⟶ Z) [Mono i] (f : X ⟶ Z)
    (h : ∀ {U} (x : X U), ∃ y, i y = f x) : ∃ g : X ⟶ Y, g ≫ i = f := by
  choose g hg using @h
  refine ⟨⟨g, ?_, ?_⟩, hom_ext _ _ (fun x => hg x)⟩
  · intro U V a x
    rw [← app_eq_iff i]
    rw [← i.natural, hg, hg, f.natural]
  · intro U x y
    rw [← app_eq_iff i]
    rw [i.app_add, hg, hg, hg, f.app_add]

end BSD.Probe.RAb

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

open BSD.Probe.RAb

/-- A subobject as a pointed subset. -/
def part (S : Subobject X) : X.Part := Part.image ⊤ S.arrow

theorem part_apply (S : Subobject X) (x : X U) :
    S.part x ↔ ∃ y, S.arrow y = x := by
  simp [part, Part.image_apply_of_mono]

@[simp] theorem arrow_part (S : Subobject X) (x : (S : P.RAb) U) : S.part (S.arrow x) :=
  Part.mem_image _ (Part.top_apply _)

@[simp] theorem part_le_iff {S T : Subobject X} : S.part ≤ T.part ↔ S ≤ T := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := lift_mono_exists T.arrow S.arrow
      (fun x => (part_apply ..).mp (h (arrow_part S x)))
    exact le_of_comm g hg
  · intro h U x hx
    obtain ⟨y,rfl⟩ := (part_apply ..).mp hx
    exact (part_apply ..).mpr ⟨_, congr_apply (ofLE_arrow h) y⟩

@[gcongr] theorem part_mono {S T : Subobject X} (h : S ≤ T) : S.part ≤ T.part :=
  part_le_iff.mpr h

theorem part_injective : Function.Injective (part (X := X)) :=
  fun _ _ h => le_antisymm (part_le_iff.mp h.le) (part_le_iff.mp h.ge)

theorem part_mk (f : Y ⟶ X) [Mono f] : (mk f).part = Part.image ⊤ f := by
  have h := Part.image_comp ⊤ (underlyingIso f).inv (mk f).arrow
  rw [underlyingIso_arrow, Part.image_top (underlyingIso f).inv] at h
  exact h.symm

end CategoryTheory.Subobject

namespace BSD.Probe.RAb

instance : WellPowered.{u} P.RAb where
  subobject_small _ := small_of_injective Subobject.part_injective

instance : SharedCat.SubobjectComplete P.RAb :=
  SharedCat.SubobjectComplete.of_hasLimits.{u} _

namespace Part

structure IsGroup (A : X.Part) : Prop where
  add ⦃U : P.C⦄ ⦃x y : X U⦄ : A x → A y → A (x+y)
  neg ⦃U : P.C⦄ ⦃x : X U⦄ : A x → A (-x)

namespace IsGroup

variable {A B : X.Part}

def subgroup (h : IsGroup A) (U : P.C) : AddSubgroup (X U) where
  carrier := {x | A x}
  zero_mem' := A.zero
  add_mem' := fun a b => h.add a b
  neg_mem' := fun a => h.neg a

theorem sub (h : IsGroup A) {x y : X U} (a : A x) (b : A y) : A (x-y) :=
  (h.subgroup U).sub_mem a b

theorem add_self (h : IsGroup A) : A + A = A :=
  le_antisymm (add_le_iff.mpr h.add) (le_add_l ..)

theorem neg_eq (h : IsGroup A) : -A = A := by
  ext
  exact ⟨fun a => by simpa using h.neg (neg_apply .. |>.mp a), fun a => h.neg a⟩

theorem sub_self (h : IsGroup A) : A - A = A := by
  rw [sub_eq_add_neg, h.neg_eq, h.add_self]

theorem of_eq (ha : A + A = A) (hn : -A = A) : IsGroup A where
  add _ _ _ a b := mono_mem ha.le (mem_add a b)
  neg _ _ a := mono_mem hn.le (mem_neg a)

theorem top : IsGroup (⊤ : X.Part) := of_eq (by simp) rfl

theorem bot : IsGroup (⊥ : X.Part) := of_eq (by simp) (by simp)

theorem plus (ha : IsGroup A) (hb : IsGroup B) : IsGroup (A+B) := by
  apply of_eq
  · rw [add_add_add_comm, ha.add_self, hb.add_self]
  · rw [neg_add, ha.neg_eq, hb.neg_eq]

theorem image (h : IsGroup A) (f : X ⟶ Y) : IsGroup (A.image f) := by
  apply of_eq
  · rw [← image_add, h.add_self]
  · rw [← image_neg, h.neg_eq]

theorem preimage (h : IsGroup A) (f : Y ⟶ X) : IsGroup (A.preimage f) where
  add _ _ _ a b := by rw [preimage_apply, f.app_add]; exact h.add a b
  neg _ _ a := by rw [preimage_apply, f.app_neg]; exact h.neg a

theorem inf (ha : IsGroup A) (hb : IsGroup B) : IsGroup (A ⊓ B) where
  add _ _ _ a b := ⟨ha.add a.1 b.1,hb.add a.2 b.2⟩
  neg _ _ a := ⟨ha.neg a.1, hb.neg a.2⟩

theorem iInf {ι : Sort*} {A : ι → X.Part} (h : ∀ i, (A i).IsGroup) :
    (⨅ i, A i).IsGroup where
  add := by
    simp only [iInf_apply]
    exact fun _ _ _ a b i => (h i).add (a i) (b i)
  neg := by
    simp only [iInf_apply]
    exact fun _ _ a i => (h i).neg (a i)

theorem iSup {ι : Sort*} {A : ι → X.Part} (h : ∀ i, (A i).IsGroup) (hd : Directed (· ≤ ·) A) :
    (⨆ i, A i).IsGroup := by
  cases isEmpty_or_nonempty ι
  · rw [_root_.iSup_of_empty]; exact bot
  · apply of_eq
    · apply le_antisymm _ (le_add_l ..)
      rw [iSup_add]
      refine iSup_le fun i => ?_
      rw [add_iSup]
      refine iSup_le fun j => ?_
      obtain ⟨k,a,b⟩ := hd i j
      exact (add_le_add a b).trans ((h k).add_self.le.trans (le_iSup _ k))
    · rw [neg_iSup]
      exact iSup_congr fun i => (h i).neg_eq

def objPre (h : IsGroup A) : P.PreAb where
  val U := h.subgroup U
  res f x := ⟨X.res f x, A.res f x.property⟩
  res_id _ := Subtype.ext (X.res_id _)
  res_comp _ _ _ := Subtype.ext (X.res_comp _ _ _)
  res_add _ _ _ := Subtype.ext (X.res_add _ _ _)

theorem objSheaf (h : IsGroup A) : h.objPre.toPre.IsSheaf where
  sep e := Subtype.ext <| X.sheaf.sep (e.mono fun _ => congrArg Subtype.val)
  glue p s u l := by
    obtain ⟨x,hx⟩ := X.sheaf.glue_map (X := h.objPre.toPre) ⟨Subtype.val,fun _ _ => rfl⟩ p s u l
    refine ⟨⟨x,A.of_loc (l.mono ?_)⟩, fun _ _ hy => Subtype.ext (hx _ _ hy)⟩
    rintro V f ⟨y,hy⟩
    rw [hx _ _ hy]
    exact y.property

def obj (h : IsGroup A) : P.RAb :=
  ⟨h.objPre, h.objSheaf, fun q => ⟨fun _ _ => Subtype.ext ((X.reduced q).allEq ..)⟩⟩

def inclusion (h : IsGroup A) : h.obj ⟶ X :=
  ⟨Subtype.val,fun _ _ => rfl,fun _ _ => rfl⟩

instance (h : IsGroup A) : Mono h.inclusion :=
  (mono_iff _).mpr fun _ _ _ => Subtype.ext

def subobject (h : IsGroup A) : Subobject X := Subobject.mk h.inclusion

@[simp] theorem part_subobject (h : IsGroup A) : h.subobject.part = A := by
  unfold subobject
  rw [Subobject.part_mk]
  ext U x
  rw [image_apply_of_mono]
  exact ⟨by rintro ⟨y,-,rfl⟩; exact y.property, fun a => ⟨⟨x,a⟩,trivial,rfl⟩⟩

end IsGroup
end Part
end BSD.Probe.RAb

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

open BSD.Probe.RAb

theorem isGroup_part (S : Subobject X) : S.part.IsGroup :=
  Part.IsGroup.top.image S.arrow

@[simp] theorem subobject_part (S : Subobject X) : S.isGroup_part.subobject = S :=
  part_injective S.isGroup_part.part_subobject

@[simp] theorem part_add_self (S : Subobject X) : S.part + S.part = S.part :=
  S.isGroup_part.add_self

@[simp] theorem part_neg (S : Subobject X) : -S.part = S.part :=
  S.isGroup_part.neg_eq

@[simp] theorem part_sub_self (S : Subobject X) : S.part - S.part = S.part :=
  S.isGroup_part.sub_self

@[simp] theorem part_top : (⊤ : Subobject X).part = ⊤ :=
  top_unique ((Part.IsGroup.top (X := X)).part_subobject.ge.trans (part_mono le_top))

@[simp] theorem part_bot : (⊥ : Subobject X).part = ⊥ :=
  bot_unique ((part_mono bot_le).trans Part.IsGroup.bot.part_subobject.le)

end CategoryTheory.Subobject

namespace BSD.Probe.RAb.Part

def span (A : X.Part) : Subobject X :=
  (IsGroup.iInf (fun S : {S : Subobject X // A ≤ S.part} => S.val.isGroup_part)).subobject

theorem part_span (A : X.Part) :
    A.span.part = ⨅ S : {S : Subobject X // A ≤ S.part}, S.val.part :=
  IsGroup.part_subobject _

theorem le_span (A : X.Part) : A ≤ A.span.part := by rw [part_span]; exact le_iInf fun S => S.property

theorem span_le {A : X.Part} {S : Subobject X} : A.span ≤ S ↔ A ≤ S.part := by
  rw [← Subobject.part_le_iff]
  refine ⟨fun h => (le_span A).trans h, fun h => ?_⟩
  rw [part_span]
  exact iInf_le (fun T : {T : Subobject X // A ≤ T.part} => T.val.part) ⟨S,h⟩

theorem gc_span : GaloisConnection (span (X := X)) Subobject.part := fun _ _ => span_le

end BSD.Probe.RAb.Part

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

open BSD.Probe.RAb

@[simp] theorem span_part (S : Subobject X) : S.part.span = S :=
  le_antisymm (Part.span_le.mpr le_rfl) (part_le_iff.mp S.part.le_span)

theorem part_inf (S T : Subobject X) : (S ⊓ T).part = S.part ⊓ T.part :=
  Part.gc_span.u_inf

theorem part_iInf {ι : Sort*} (S : ι → Subobject X) :
    (⨅ i, S i).part = ⨅ i, (S i).part :=
  Part.gc_span.u_iInf

theorem part_sup (S T : Subobject X) : (S ⊔ T).part = S.part + T.part := by
  apply le_antisymm
  · have e := (S.isGroup_part.plus T.isGroup_part).part_subobject
    rw [← e, part_le_iff]
    apply sup_le <;> rw [← part_le_iff,e]
    · exact Part.le_add_l ..
    · exact Part.le_add_r ..
  · exact (add_le_add (part_mono le_sup_left) (part_mono le_sup_right)).trans
      (part_add_self _).le

theorem part_iSup {ι : Sort*} (S : ι → Subobject X) (hd : Directed (· ≤ ·) S) :
    (⨆ i, S i).part = ⨆ i, (S i).part := by
  apply le_antisymm _ (iSup_le fun i => part_mono (le_iSup _ i))
  have hd' : Directed (· ≤ ·) (fun i => (S i).part) := fun i j => by
    obtain ⟨k,a,b⟩ := hd i j; exact ⟨k,part_mono a,part_mono b⟩
  have e := (Part.IsGroup.iSup (fun i => (S i).isGroup_part) hd').part_subobject
  rw [← e, part_le_iff]
  refine iSup_le fun i => ?_
  rw [← part_le_iff,e]; exact le_iSup (fun j => (S j).part) i

theorem part_image (f : X ⟶ Y) : (imageSubobject f).part = Part.image ⊤ f := by
  have h := Part.image_comp ⊤ (factorThruImage f) (Limits.image.ι f)
  rw [Limits.image.fac, Part.image_top (factorThruImage f)] at h
  exact (part_mk (Limits.image.ι f)).trans h.symm

theorem part_push (S : Subobject X) (f : X ⟶ Y) :
    (S.push f).part = S.part.image f :=
  (part_image _).trans (Part.image_comp _ _ _)

theorem factors_part (S : Subobject X) (f : Y ⟶ X) :
    S.Factors f ↔ ∀ ⦃U⦄ (x : Y U), S.part (f x) := by
  constructor
  · intro h U x
    exact (part_apply ..).mpr ⟨_, congr_apply (factorThru_arrow _ _ h) x⟩
  · intro h
    exact (factors_iff ..).mpr <| lift_mono_exists S.arrow f fun x =>
      (part_apply ..).mp (h x)

theorem part_eq_of_factors (S : Subobject X) (A : X.Part) (ha : A.IsGroup)
    (h : ∀ {Y} (f : Y ⟶ X), S.Factors f ↔ ∀ ⦃U⦄ (x : Y U), A (f x)) :
    S.part = A := by
  apply le_antisymm
  · intro U x hx
    obtain ⟨y,rfl⟩ := (part_apply ..).mp hx
    exact (h _).mp S.factors_self y
  · rw [← ha.part_subobject, part_le_iff]
    exact le_of_factors <| (h _).mpr fun _ x =>
      Part.mono_mem ha.part_subobject.le (arrow_part _ x)

theorem part_pull (S : Subobject Y) (f : X ⟶ Y) :
    (S.pull f).part = S.part.preimage f :=
  part_eq_of_factors _ _ (S.isGroup_part.preimage f) fun g =>
    (pullback_factors_iff f S g).trans (factors_part _ _)

theorem part_kernel (f : X ⟶ Y) :
    (kernelSubobject f).part = Part.preimage ⊥ f := by
  refine part_eq_of_factors _ _ (Part.IsGroup.bot.preimage f) fun g => ?_
  rw [kernelSubobject_factors_iff]
  exact ⟨fun h _ x => congr_apply h x, fun h => hom_ext _ _ fun x => h x⟩

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
