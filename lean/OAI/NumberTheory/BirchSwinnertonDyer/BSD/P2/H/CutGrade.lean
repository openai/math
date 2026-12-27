module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Arithmetic grades
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

variable {A : Arith} {X : A.C} {S T : Subobject X} {L U : Cut X}

lemma mass_grade (h : S ≤ T) :
    mass (S.grade T) = mass (T : A.C) - mass (S : A.C) := by
  exact eq_sub_of_add_eq' (mass_shortExact (Subobject.gradeSC_shortExact h)).symm

lemma deg_grade (h : S ≤ T) :
    deg (S.grade T) = subdeg T - subdeg S := by
  exact eq_sub_of_add_eq' (deg_shortExact (Subobject.gradeSC_shortExact h)).symm

lemma subdeg_ofGrade (S T : Subobject X) (R : Subobject (S.grade T)) :
    subdeg (S.ofGrade T R) = subdeg R + subdeg S := by
  rw [Subobject.ofGrade, subdeg_pull_epi, subdeg_push_mono, ← subdeg_kernelSubobject,
    Subobject.kernel_proj]

lemma mass_ofGrade (S T : Subobject X) (R : Subobject (S.grade T)) :
    mass (S.ofGrade T R : A.C) = mass (R : A.C) + mass (S : A.C) := by
  rw [← size_liftCut, Subobject.ofGrade, liftCut_pull, liftCut_push,
    size_pullCut, pushCut_top_of_epi, top_inf_eq, size_pushCut_mono,
    size_liftCut, pullCut_proj_bot, size_liftCut]

lemma mass_cutGrade (hl : Rational L) (hu : Rational U) (h : L ≤ U) :
    mass (cutGrade L U) = size U - size L := by
  rw [cutGrade, mass_grade (hl.sat_mono hu h), hu.mass_sat, hl.mass_sat]

lemma deg_cutGrade (hl : Rational L) (hu : Rational U) (h : L ≤ U) :
    deg (cutGrade L U) = cutDeg U - cutDeg L :=
  deg_grade (hl.sat_mono hu h)

lemma Saturated.bundle_grade (hs : Saturated S) (T : Subobject X) :
    Bundle (S.grade T) := by
  have := hs.bundle
  unfold Subobject.grade
  infer_instance

instance [Bundle S.quot] : Bundle (S.grade T) :=
  (show Saturated S from inferInstanceAs (Bundle S.quot)).bundle_grade _

lemma Rational.bundle_cutGrade (hl : Rational L) (U : Cut X) :
    Bundle (cutGrade L U) :=
  hl.saturated.bundle_grade _


lemma liftCut_ofGrade (L U : Cut X) (Q : Subobject (cutGrade L U)) :
    liftCut ((sat L).ofGrade (sat U) Q) = cutGradeOut L U (liftCut Q) := by
  rw [Subobject.ofGrade, cutGradeOut, liftCut_pull, liftCut_push]

lemma liftCut_toGrade (L U : Cut X) (P : Subobject X) :
    liftCut ((sat L).toGrade (sat U) P) = cutGradeIn L U (liftCut P) := by
  rw [Subobject.toGrade, cutGradeIn, liftCut_pull, liftCut_push]

lemma cutGradeOut_le_iff (P Q : Cut (cutGrade L U)) :
    cutGradeOut L U P ≤ cutGradeOut L U Q ↔ P ≤ Q := by
  rw [cutGradeOut, cutGradeOut, pullCut_le_pullCut_iff, pushCut_le_pushCut_iff]

lemma cutGradeOut_mono (L U : Cut X) : Monotone (cutGradeOut L U) :=
  fun P Q => (cutGradeOut_le_iff P Q).mpr

lemma cutGradeOut_isometry (L U : Cut X) : Isometry (cutGradeOut L U) :=
  (isometry_pullCut (sat L).proj).comp (isometry_pushCut ((sat L).gradeι (sat U)))

lemma cutGradeOut_injective (L U : Cut X) : Function.Injective (cutGradeOut L U) :=
  (cutGradeOut_isometry L U).injective

lemma cutGradeOut_sup (P Q : Cut (cutGrade L U)) :
    cutGradeOut L U (P ⊔ Q) = cutGradeOut L U P ⊔ cutGradeOut L U Q := by
  rw [cutGradeOut, pushCut_sup, pullCut_sup]
  rfl

lemma cutGradeOut_inf (P Q : Cut (cutGrade L U)) :
    cutGradeOut L U (P ⊓ Q) = cutGradeOut L U P ⊓ cutGradeOut L U Q := by
  rw [cutGradeOut, pushCut_inf, pullCut_inf]
  rfl

lemma cutGradeOut_bot (hl : Rational L) (U : Cut X) :
    cutGradeOut L U ⊥ = L := by
  rw [cutGradeOut, pushCut_bot, pullCut_proj_bot, hl.liftCut_sat]

lemma cutGradeOut_top (hl : Rational L) (hu : Rational U) (h : L ≤ U) :
    cutGradeOut L U ⊤ = U := by
  rw [cutGradeOut, pushCut_top, Subobject.image_gradeι, liftCut_push,
    pullCut_pushCut, pullCut_proj_bot, hl.liftCut_sat, hu.liftCut_sat, sup_eq_right.mpr h]

lemma le_cutGradeOut (hl : Rational L) (Q : Cut (cutGrade L U)) :
    L ≤ cutGradeOut L U Q :=
  (cutGradeOut_bot hl U).ge.trans (cutGradeOut_mono _ _ bot_le)

lemma cutGradeOut_le (hl : Rational L) (hu : Rational U) (h : L ≤ U)
    (Q : Cut (cutGrade L U)) :
    cutGradeOut L U Q ≤ U :=
  (cutGradeOut_mono _ _ le_top).trans (cutGradeOut_top hl hu h).le

lemma size_cutGradeOut (hl : Rational L) (Q : Cut (cutGrade L U)) :
    size (cutGradeOut L U Q) = size Q + size L := by
  rw [cutGradeOut, size_pullCut, pushCut_top_of_epi, top_inf_eq, pullCut_proj_bot,
    hl.liftCut_sat, size_pushCut_mono]

lemma rational_cutGradeOut {Q : Cut (cutGrade L U)} :
    Rational (cutGradeOut L U Q) ↔ Rational Q := by
  rw [cutGradeOut, rational_pull_iff, rational_push_iff]

lemma Rational.cutGradeOut {Q : Cut (cutGrade L U)} (hq : Rational Q) :
    Rational (cutGradeOut L U Q) :=
  rational_cutGradeOut.mpr hq

lemma sat_cutGradeOut (hl : Rational L) (hu : Rational U) (h : L ≤ U)
    {Q : Cut (cutGrade L U)} (hq : Rational Q) :
    sat (cutGradeOut L U Q) = (sat L).ofGrade (sat U) (sat Q) := by
  rw [cutGradeOut, Subobject.ofGrade, (hq.push _).sat_pull, hq.sat_push_mono]
  rw [Subobject.image_gradeι]
  apply hu.saturated.push _ (saturated_image_of_epi _)
  rw [Subobject.kernel_proj]
  exact hl.sat_mono hu h

lemma cutDeg_cutGradeOut (hl : Rational L) (hu : Rational U) (h : L ≤ U)
    {Q : Cut (cutGrade L U)} (hq : Rational Q) :
    cutDeg (cutGradeOut L U Q) = cutDeg Q + cutDeg L := by
  simp only [← subdeg_sat, sat_cutGradeOut hl hu h hq, subdeg_ofGrade]

lemma cutGradeIn_mono (L U : Cut X) : Monotone (cutGradeIn L U) :=
  (pullCut_mono _).comp (pushCut_mono _)

lemma Rational.cutGradeIn {P : Cut X} (hp : Rational P) (L U : Cut X) :
    Rational (cutGradeIn L U P) :=
  (hp.push (sat L).proj).pull _

@[simp]
lemma cutGradeIn_out (L U : Cut X) (Q : Cut (cutGrade L U)) :
    cutGradeIn L U (cutGradeOut L U Q) = Q := by
  rw [cutGradeOut, cutGradeIn, pushCut_pullCut_of_epi, pullCut_pushCut_of_mono]

lemma cutGradeOut_in_eq (hl : Rational L) (hu : Rational U) (P : Cut X) :
    cutGradeOut L U (cutGradeIn L U P) = (L ⊔ U) ⊓ (L ⊔ P) := by
  rw [cutGradeOut, cutGradeIn, pushCut_pullCut, pullCut_inf, pullCut_pushCut]
  rw [pushCut_top, Subobject.image_gradeι, liftCut_push, pullCut_pushCut, pullCut_proj_bot,
    hl.liftCut_sat, hu.liftCut_sat]

variable {P : Cut X}

lemma cutGradeOut_in (hl : Rational L) (hu : Rational U) (h : L ≤ P) (k : P ≤ U) :
    cutGradeOut L U (cutGradeIn L U P) = P := by
  rw [cutGradeOut_in_eq hl hu, sup_eq_right.mpr (h.trans k), sup_eq_right.mpr h,
    inf_eq_right.mpr k]

lemma size_cutGradeIn (hl : Rational L) (hu : Rational U) (h : L ≤ P) (k : P ≤ U) :
    size (cutGradeIn L U P) = size P - size L := by
  rw [eq_sub_iff_add_eq, ← size_cutGradeOut hl, cutGradeOut_in hl hu h k]

lemma cutDeg_cutGradeIn (hl : Rational L) (hu : Rational U) (hp : Rational P)
    (h : L ≤ P) (k : P ≤ U) :
    cutDeg (cutGradeIn L U P) = cutDeg P - cutDeg L := by
  rw [eq_sub_iff_add_eq, ← cutDeg_cutGradeOut hl hu (h.trans k) (hp.cutGradeIn L U),
    cutGradeOut_in hl hu h k]

lemma sat_cutGradeIn (hl : Rational L) (hp : Rational P) (h : L ≤ P) (U : Cut X) :
    sat (cutGradeIn L U P) = (sat L).toGrade (sat U) (sat P) := by
  rw [cutGradeIn, (hp.push _).sat_pull, hp.sat_push _ (saturated_image_of_epi _)]
  · rfl
  rw [pullCut_proj_bot, hl.liftCut_sat]
  exact h

def cutGradeInterval (hl : Rational L) (hu : Rational U) (h : L ≤ U) :
    Cut (cutGrade L U) ≃o Set.Icc L U where
  toFun Q := ⟨cutGradeOut L U Q, le_cutGradeOut hl Q, cutGradeOut_le hl hu h Q⟩
  invFun P := cutGradeIn L U P
  left_inv Q := cutGradeIn_out L U Q
  right_inv P := Subtype.ext (cutGradeOut_in hl hu P.2.1 P.2.2)
  map_rel_iff' := cutGradeOut_le_iff _ _

/-- Grade isomorphisms at either endpoint. -/
noncomputable def cutGradeTopIso (L : Cut X) :
    cutGrade L ⊤ ≅ (sat L).quot := by
  rw [cutGrade, sat_top]
  exact asIso ((sat L).gradeι ⊤)

noncomputable def cutGradeBotIso (U : Cut X) [Bundle X] :
    cutGrade ⊥ U ≅ (sat U : A.C) := by
  rw [cutGrade, sat_bot]
  exact (asIso (Subobject.gradeπ ⊥ _)).symm

noncomputable def cutGradeBotTopIso (X : A.C) [Bundle X] :
    cutGrade (⊥ : Cut X) ⊤ ≅ X := by
  apply (cutGradeBotIso _).trans
  rw [sat_top]
  exact asIso (⊤ : Subobject X).arrow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
