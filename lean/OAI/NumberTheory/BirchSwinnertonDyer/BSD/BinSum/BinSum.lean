module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Binary sums of subobjects
-/

@[expose] public section

noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B X Y Z : C} (s : BinSum A B) (t : BinSum X Y)
variable (U : Subobject A) (V : Subobject B)
variable {U' : Subobject X} {V' : Subobject Y} {W : Subobject Z}

/-- The sum of two subobjects. -/
def subobj : Subobject s.pt := U.push s.inl ⊔ V.push s.inr

lemma subobj_mono {U U' : Subobject A} {V V' : Subobject B} (h : U ≤ U') (k : V ≤ V') :
    s.subobj U V ≤ s.subobj U' V' := sup_le_sup (push_mono _ h) (push_mono _ k)

lemma mapsTo_inl : MapsTo s.inl U (s.subobj U V) := le_sup_left

lemma mapsTo_inr : MapsTo s.inr V (s.subobj U V) := le_sup_right

variable {U V} in
lemma mapsTo_subobj_left {f : s.pt ⟶ Z} :
    MapsTo f (s.subobj U V) W ↔ MapsTo (s.inl ≫ f) U W ∧ MapsTo (s.inr ≫ f) V W := by
  rw [subobj, MapsTo.sup_left_iff, MapsTo.comp_push, MapsTo.comp_push]

lemma mapsTo_fst : MapsTo s.fst (s.subobj U V) U := by
  rw [mapsTo_subobj_left, s.inl_fst, s.inr_fst]
  exact ⟨MapsTo.id _, MapsTo.zero _ _⟩

lemma mapsTo_snd : MapsTo s.snd (s.subobj U V) V := by
  rw [mapsTo_subobj_left, s.inl_snd, s.inr_snd]
  exact ⟨MapsTo.zero _ _, MapsTo.id _⟩

section MapsTo

variable {U V}

lemma mapsTo_subobj_right {f : Z ⟶ s.pt} :
    MapsTo f W (s.subobj U V) ↔ MapsTo (f ≫ s.fst) W U ∧ MapsTo (f ≫ s.snd) W V := by
  refine ⟨fun h => ⟨h.comp (s.mapsTo_fst ..), h.comp (s.mapsTo_snd ..)⟩, ?_⟩
  rintro ⟨h, k⟩
  rw [← s.lift_fst_snd f]
  exact (h.comp (s.mapsTo_inl ..)).add (k.comp (s.mapsTo_inr ..))

lemma mapsTo_desc {f : A ⟶ Z} {g : B ⟶ Z} :
    MapsTo (s.desc f g) (s.subobj U V) W ↔ MapsTo f U W ∧ MapsTo g V W := by
  rw [mapsTo_subobj_left, inl_desc, inr_desc]

lemma mapsTo_lift {f : Z ⟶ A} {g : Z ⟶ B} :
    MapsTo (s.lift f g) W (s.subobj U V) ↔ MapsTo f W U ∧ MapsTo g W V := by
  rw [mapsTo_subobj_right, lift_fst, lift_snd]

lemma mapsTo_mat {a : A ⟶ X} {b : B ⟶ X} {c : A ⟶ Y} {d : B ⟶ Y} :
    MapsTo (s.mat t a b c d) (s.subobj U V) (t.subobj U' V') ↔
      MapsTo a U U' ∧ MapsTo b V U' ∧ MapsTo c U V' ∧ MapsTo d V V' := by
  simp [mat, mapsTo_lift, mapsTo_desc, and_assoc]

lemma mapsTo_map {f : A ⟶ X} {g : B ⟶ Y} :
    MapsTo (s.map t f g) (s.subobj U V) (t.subobj U' V') ↔ MapsTo f U U' ∧ MapsTo g V V' := by
  simp [map, mapsTo_mat, MapsTo.zero]

end MapsTo

lemma subobj_eq_pull :
    s.subobj U V = U.pull s.fst ⊓ V.pull s.snd := by
  apply eq_of_forall_le_iff
  intro W
  rw [← MapsTo.id_iff, mapsTo_subobj_right, id_comp, id_comp, le_inf_iff,
    mapsTo_iff_le_pull, mapsTo_iff_le_pull]

@[simp]
lemma subobj_top : s.subobj ⊤ ⊤ = ⊤ := by simp [subobj_eq_pull]

@[simp]
lemma subobj_bot : s.subobj ⊥ ⊥ = ⊥ := by simp [subobj]

lemma push_map (f : A ⟶ X) (g : B ⟶ Y) :
    (s.subobj U V).push (s.map t f g) = t.subobj (U.push f) (V.push g) := by
  simp [subobj, push_sup, ← push_comp]

lemma pull_map (f : X ⟶ A) (g : Y ⟶ B) :
    (s.subobj U V).pull (t.map s f g) = t.subobj (U.pull f) (V.pull g) := by
  simp [subobj_eq_pull, pull_inf, ← pull_comp]

lemma imageSubobject_map (f : A ⟶ X) (g : B ⟶ Y) :
    imageSubobject (s.map t f g) = t.subobj (imageSubobject f) (imageSubobject g) := by
  simpa [push_top] using s.push_map t ⊤ ⊤ f g

lemma kernelSubobject_map (f : A ⟶ X) (g : B ⟶ Y) :
    kernelSubobject (s.map t f g) = s.subobj (kernelSubobject f) (kernelSubobject g) := by
  simpa [pull_bot] using t.pull_map s ⊥ ⊥ f g

lemma push_fst : (s.subobj U V).push s.fst = U := by
  simp [subobj, push_sup, ← push_comp]

lemma push_snd : (s.subobj U V).push s.snd = V := by
  simp [subobj, push_sup, ← push_comp]

lemma pull_inl : (s.subobj U V).pull s.inl = U := by
  simp [subobj_eq_pull, pull_inf, ← pull_comp]

lemma pull_inr : (s.subobj U V).pull s.inr = V := by
  simp [subobj_eq_pull, pull_inf, ← pull_comp]

@[simp]
lemma subobj_le {U U' : Subobject A} {V V' : Subobject B} :
    s.subobj U V ≤ s.subobj U' V' ↔ U ≤ U' ∧ V ≤ V' := by
  rw [subobj_eq_pull s U', le_inf_iff, ← push_le_iff_le_pull, ← push_le_iff_le_pull,
    push_fst, push_snd]

@[simp]
lemma subobj_inj {U U' : Subobject A} {V V' : Subobject B} :
    s.subobj U V = s.subobj U' V' ↔ U = U' ∧ V = V' := by
  rw [le_antisymm_iff, subobj_le, subobj_le, and_and_and_comm, ← le_antisymm_iff,
    ← le_antisymm_iff]

lemma map_mono_iff (f : A ⟶ X) (g : B ⟶ Y) : Mono (s.map t f g) ↔ Mono f ∧ Mono g := by
  rw [← kernel_eq_bot_iff, kernelSubobject_map, ← s.subobj_bot, subobj_inj,
    kernel_eq_bot_iff, kernel_eq_bot_iff]

lemma map_epi_iff (f : A ⟶ X) (g : B ⟶ Y) : Epi (s.map t f g) ↔ Epi f ∧ Epi g := by
  rw [← image_eq_top_iff, imageSubobject_map, ← t.subobj_top, subobj_inj,
    image_eq_top_iff, image_eq_top_iff]

/-- Binary sum of subobjects. -/
@[instance_reducible, simps -isSimp]
def subSum : BinSum (U : C) (V : C) where
  pt := s.subobj U V
  fst := (s.mapsTo_fst ..).restrict
  snd := (s.mapsTo_snd ..).restrict
  inl := (s.mapsTo_inl ..).restrict
  inr := (s.mapsTo_inr ..).restrict
  inl_fst := by rw [← cancel_mono U.arrow]; simp
  inl_snd := by rw [← cancel_mono V.arrow]; simp
  inr_fst := by rw [← cancel_mono U.arrow]; simp
  inr_snd := by rw [← cancel_mono V.arrow]; simp
  total := by
    rw [← cancel_mono (s.subobj U V).arrow]
    simp only [add_comp, assoc, MapsTo.restrict_arrow, MapsTo.restrict_arrow_assoc, id_comp]
    rw [← comp_add, s.total, comp_id]

lemma subSum_arrow :
    (s.subobj U V).arrow = (s.subSum U V).map s U.arrow V.arrow := by
  apply s.hom_ext <;> simp [subSum_fst, subSum_snd]

/-- Binary sum of quotients. -/
@[instance_reducible, simps -isSimp]
def quotSum : BinSum U.quot V.quot where
  pt := (s.subobj U V).quot
  fst := (s.mapsTo_fst ..).quot
  snd := (s.mapsTo_snd ..).quot
  inl := (s.mapsTo_inl ..).quot
  inr := (s.mapsTo_inr ..).quot
  inl_fst := by rw [← cancel_epi U.proj]; simp
  inl_snd := by rw [← cancel_epi U.proj]; simp
  inr_fst := by rw [← cancel_epi V.proj]; simp
  inr_snd := by rw [← cancel_epi V.proj]; simp
  total := by
    rw [← cancel_epi (s.subobj U V).proj]
    simp only [comp_add, MapsTo.proj_quot_assoc, MapsTo.proj_quot, comp_id]
    rw [← assoc, ← assoc s.snd, ← add_comp, s.total, id_comp]

lemma quotSum_proj :
    (s.subobj U V).proj = s.map (s.quotSum U V) U.proj V.proj := by
  apply s.hom_ext' <;> simp [quotSum_inl, quotSum_inr]

section Naturality
variable {U V} {a : A ⟶ X} {b : B ⟶ X} {c : A ⟶ Y} {d : B ⟶ Y}
  (ha : MapsTo a U U') (hb : MapsTo b V U') (hc : MapsTo c U V') (hd : MapsTo d V V')

lemma restrict_mat :
    ((s.mapsTo_mat t).mpr ⟨ha, hb, hc, hd⟩).restrict =
      (s.subSum U V).mat (t.subSum U' V') ha.restrict hb.restrict hc.restrict hd.restrict := by
  rw [← cancel_mono (t.subobj U' V').arrow, MapsTo.restrict_arrow,
    subSum_arrow, subSum_arrow, mat_map, map_mat]
  simp

lemma quot_mat :
    ((s.mapsTo_mat t).mpr ⟨ha, hb, hc, hd⟩).quot =
      (s.quotSum U V).mat (t.quotSum U' V') ha.quot hb.quot hc.quot hd.quot := by
  rw [← cancel_epi (s.subobj U V).proj, MapsTo.proj_quot,
    quotSum_proj, quotSum_proj, mat_map, map_mat]
  simp

lemma restrict_map :
    ((s.mapsTo_map t).mpr ⟨ha, hd⟩).restrict =
      (s.subSum U V).map (t.subSum U' V') ha.restrict hd.restrict := by
  rw [← cancel_mono (t.subobj U' V').arrow, MapsTo.restrict_arrow,
    subSum_arrow, subSum_arrow, map_map, map_map]
  simp

lemma quot_map :
    ((s.mapsTo_map t).mpr ⟨ha, hd⟩).quot =
      (s.quotSum U V).map (t.quotSum U' V') ha.quot hd.quot := by
  rw [← cancel_epi (s.subobj U V).proj, MapsTo.proj_quot,
    quotSum_proj, quotSum_proj, map_map, map_map]
  simp

end Naturality

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
