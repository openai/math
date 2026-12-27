module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub

/-!
# Full residue complex and stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Abelian C] [HasColimitsOfShape ℝ C]
  (R : Stack C) (i : ℤ) {s t u : ℝ}

namespace Stack

def range : ℝ ⥤ C where
  obj s := (R.slot s).term i
  map _ := R.slide _ _ i
  map_id _ := R.slide_id _ _
  map_comp f _ := (R.slide_comp ((min_le_left ..).trans f.le) _).symm

def hall := colimit (R.range i)

def enter (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ R.hall i :=
  colimit.ι (R.range i) s

@[reassoc] lemma slide_enter (h : s ≤ t) :
    R.slide s t i ≫ R.enter t i = R.enter s i :=
  colimit.w (R.range i) (homOfLE h)

variable {i} {A : C} (f : ∀ s, (R.slot s).term i ⟶ A)
  (w : ∀ ⦃s t⦄, s ≤ t → R.slide s t i ≫ f t = f s)

def leave : R.hall i ⟶ A :=
  colimit.desc (R.range i) ⟨A, {
    app := f
    naturality _ _ g := (w g.le).trans (comp_id _).symm
  }⟩

@[reassoc] lemma enter_leave (s) : R.enter s i ≫ R.leave f w = f s :=
  colimit.ι_desc _ _

lemma enter_ext {x y : R.hall i ⟶ A} (h : ∀ s, R.enter s i ≫ x = R.enter s i ≫ y) :
    x = y := colimit.hom_ext h

def survey (s : ℝ) (i : ℤ) : R.hall i ⟶ (R.slot s).term i :=
  R.leave (fun t => R.slide t s i)
    (fun _ _ h => R.slide_comp ((min_le_left ..).trans h) _)

@[reassoc (attr := simp)]
lemma enter_survey (s t : ℝ) (i : ℤ) :
    R.enter s i ≫ R.survey t i = R.slide s t i :=
  R.enter_leave _ _ _

instance (s : ℝ) (i : ℤ) : IsSplitMono (R.enter s i) :=
  .mk ⟨⟨R.survey _ _, by simp⟩⟩

@[reassoc] lemma survey_slide (h : s ≤ t) (i : ℤ) :
    R.survey t i ≫ R.slide t s i = R.survey s i :=
  R.enter_ext fun _ => by simp [R.slide_comp ((min_le_right ..).trans h)]

section
variable [SubobjectComplete C] [HasExactColimitsOfShape ℝ C]

lemma iSup_inf_enter (S : Subobject (R.hall i)) :
    ⨆ s, S ⊓ imageSubobject (R.enter s i) = S := by
  have em : Monotone (fun s => imageSubobject (R.enter s i)) := by
    intro s t l
    change imageSubobject (R.enter s i) ≤ _
    rw [← R.slide_enter _ l, image_comp]
    exact push_le_image ..
  have eh : ⨆ s, imageSubobject (R.enter s i) = ⊤ :=
    (colimit.isColimit (R.range i)).iSup_image_eq_top
  rw [← inf_iSup_of_monotone em, eh, inf_top_eq]

lemma survey_ext {x y : A ⟶ R.hall i}
    (h : ∀ s, x ≫ R.survey s i = y ≫ R.survey s i) : x = y := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← R.iSup_inf_enter (imageSubobject _), iSup_eq_bot]
  intro s
  apply le_bot_iff.mp
  have ex : imageSubobject (x - y) ≤ pull (R.survey s i) ⊥ := by
    rw [pull_bot, image_le_kernel_iff, Preadditive.sub_comp, h, sub_self]
  apply (inf_le_inf_right _ ex).trans
  rw [inf_comm, ← push_pull, ← pull_comp, enter_survey, slide_id, pull_id, push_bot]
end

lemma hall_iso (p : ℕ) (h : ∀ s, IsIso (p • 𝟙 ((R.slot s).term i))) :
    IsIso (p • 𝟙 (R.hall i)) := by
  let w : R.range i ⟶ R.range i := {
    app := fun _ => p • 𝟙 _
    naturality := fun _ _ _ => by simp
  }
  have : IsIso w := (NatTrans.isIso_iff_isIso_app _).mpr h
  have e : p • 𝟙 (R.hall i) = colim.map w := by
    apply R.enter_ext
    intro s
    erw [ι_colimMap]
    change _ = (p • 𝟙 ((R.slot s).term i)) ≫ R.enter s i
    rw [Preadditive.comp_nsmul, comp_id, Preadditive.nsmul_comp, id_comp]
  rw [e]
  exact inferInstanceAs (IsIso (colim.map w))

end Stack

namespace Reactor
variable {R} (r : Reactor R)
  [SubobjectComplete C] [HasExactColimitsOfShape ℝ C]

def send (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ R.hall (i+1) :=
  let b := max R.base s
  R.slide s b i ≫ r.jump b (b + R.gain) i ≫ R.enter _ _

omit [SubobjectComplete C] [HasExactColimitsOfShape ℝ C] in
@[reassoc] lemma send_survey (s t : ℝ) :
    r.send s i ≫ R.survey t _ = r.jump s t i := by
  simp only [send, assoc, Stack.enter_survey, r.jump_slide (le_max_left ..) le_rfl,
    r.slide_jump ((min_le_left ..).trans (le_max_right ..))]

lemma send_eq (hb : R.base ≤ s) (ht : s + R.gain ≤ t) :
    r.send s i = r.jump s t i ≫ R.enter t _ :=
  R.survey_ext fun _ => by simp [send_survey, r.jump_slide hb ht]

lemma slide_send (h : s ≤ t) :
    R.slide s t i ≫ r.send t i = r.send s i :=
  R.survey_ext fun _ => by simp [send_survey, r.slide_jump ((min_le_left ..).trans h)]

def dh : R.hall i ⟶ R.hall (i+1) :=
  R.leave (fun _ => r.send _ _) (fun _ _ => r.slide_send i)

@[reassoc] lemma enter_dh (s : ℝ) :
    R.enter s i ≫ r.dh i = r.send s i :=
  R.enter_leave ..

@[reassoc] lemma dh_survey (s : ℝ) :
    r.dh i ≫ R.survey s _ = R.survey s _ ≫ r.d s i :=
  R.enter_ext fun _ => by simp [enter_dh_assoc, send_survey, jump]

@[instance_reducible]
def arcade : CochainComplex C ℤ :=
  .of R.hall r.dh fun _ => R.survey_ext fun _ => by simp [dh_survey, dh_survey_assoc]

@[reassoc] lemma arcade_d : r.arcade.d i (i+1) = r.dh i :=
  CochainComplex.of_d R.hall r.dh i

@[reassoc] lemma enter_d (hb : R.base ≤ s) (ht : s + R.gain ≤ t) :
    R.enter s i ≫ r.arcade.d i (i+1) = r.jump s t i ≫ R.enter t _ := by
  rw [arcade_d, enter_dh, r.send_eq i hb ht]

end Reactor
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
