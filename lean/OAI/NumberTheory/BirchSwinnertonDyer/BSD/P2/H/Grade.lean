module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# HN slope calculus on arithmetic grades
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.SharedCat

variable {A : Arith} {X : A.C}
variable {S T R : Subobject X} {L U P Q : Cut X}

/-! ## Arbitrary subobject intervals -/

lemma chi_grade (h : S ≤ T) (b : ℝ) :
    chi (S.grade T) b = subchi T b - subchi S b := by
  simp only [chi, subchi, deg_grade h, mass_grade h, subdeg]
  ring

lemma subchi_ofGrade (S T : Subobject X) (R : Subobject (S.grade T)) (b : ℝ) :
    subchi (S.ofGrade T R) b = subchi R b + subchi S b := by
  simp only [subchi, chi, ← subdeg.eq_1, subdeg_ofGrade, mass_ofGrade]
  ring

lemma subchi_toGrade (hs : S ≤ R) (ht : R ≤ T) (b : ℝ) :
    subchi (S.toGrade T R) b = subchi R b - subchi S b := by
  rw [eq_sub_iff_add_eq, ← subchi_ofGrade, Subobject.ofGrade_toGrade,
    sup_eq_right.mpr hs, sup_eq_right.mpr (hs.trans ht), inf_eq_right.mpr ht]

lemma subchi_le_H0_grade (hs : S ≤ R) (ht : R ≤ T) (b : ℝ) :
    subchi R b - subchi S b ≤ H0 (S.grade T) b := by
  rw [← subchi_toGrade hs ht]
  exact subchi_le_H0 ..

lemma subchi_le_H1_grade (hs : S ≤ R) (ht : R ≤ T) (b : ℝ) :
    subchi R b - subchi T b ≤ H1 (S.grade T) b := by
  rw [H1, chi_grade (hs.trans ht)]
  linarith only [subchi_le_H0_grade hs ht b]

lemma exists_H0_grade (h : S ≤ T) (b : ℝ) :
    ∃ R : Subobject X, S ≤ R ∧ R ≤ T ∧ subchi R b - subchi S b = H0 (S.grade T) b := by
  obtain ⟨R, hR⟩ := exists_subchi_eq (S.grade T) b
  let i := Subobject.gradeInterval h R
  refine ⟨_, i.2.1, i.2.2, ?_⟩
  change subchi (S.ofGrade T R) b - _ = _
  rw [subchi_ofGrade, add_sub_cancel_right, hR]

lemma H0_grade_le (h : S ≤ T) {b r : ℝ}
    (hr : ∀ R : Subobject X, S ≤ R → R ≤ T → subchi R b - subchi S b ≤ r) :
    H0 (S.grade T) b ≤ r := by
  obtain ⟨R,hs,ht,e⟩ := exists_H0_grade h b
  exact e.ge.trans (hr R hs ht)

lemma H1_grade_le (h : S ≤ T) {b r : ℝ}
    (hr : ∀ R : Subobject X, S ≤ R → R ≤ T → subchi R b - subchi T b ≤ r) :
    H1 (S.grade T) b ≤ r := by
  rw [H1, chi_grade h, sub_le_iff_le_add]
  exact H0_grade_le h (fun R hs ht => by linarith only [hr R hs ht])

lemma H0_grade_add (hs : S ≤ R) (ht : R ≤ T) (b : ℝ) :
    H0 (S.grade T) b ≤ H0 (S.grade R) b + H0 (R.grade T) b :=
  H0_shortExact (Subobject.gradeSC₃_shortExact hs ht) b

lemma H1_grade_add (hs : S ≤ R) (ht : R ≤ T) (b : ℝ) :
    H1 (S.grade T) b ≤ H1 (S.grade R) b + H1 (R.grade T) b :=
  H1_shortExact (Subobject.gradeSC₃_shortExact hs ht) b

/-! ## Rational cut intervals -/

section
variable (hl : Rational L) (hu : Rational U) (h : L ≤ U)
include hl hu h

lemma chi_cutGrade (b : ℝ) :
    chi (cutGrade L U) b = cutChi U b - cutChi L b := by
  rw [chi, deg_cutGrade hl hu h, mass_cutGrade hl hu h, cutChi, cutChi]
  ring

lemma cutChi_cutGradeOut {P : Cut (cutGrade L U)} (hp : Rational P) (b : ℝ) :
    cutChi (cutGradeOut L U P) b = cutChi P b + cutChi L b := by
  rw [cutChi, cutDeg_cutGradeOut hl hu h hp, size_cutGradeOut hl, cutChi, cutChi]
  ring

omit h in
lemma cutChi_cutGradeIn (hp : Rational P) (h1 : L ≤ P) (h2 : P ≤ U) (b : ℝ) :
    cutChi (cutGradeIn L U P) b = cutChi P b - cutChi L b := by
  rw [cutChi, cutDeg_cutGradeIn hl hu hp h1 h2, size_cutGradeIn hl hu h1 h2, cutChi, cutChi]
  ring

omit h in
lemma cutChi_le_H0_grade (hp : Rational P) (h1 : L ≤ P) (h2 : P ≤ U) (b : ℝ) :
    cutChi P b - cutChi L b ≤ H0 (cutGrade L U) b := by
  rw [← cutChi_cutGradeIn hl hu hp h1 h2]
  exact (hp.cutGradeIn L U).le_H0 b

omit h in
lemma cutChi_le_H1_grade (hp : Rational P) (h1 : L ≤ P) (h2 : P ≤ U) (b : ℝ) :
    cutChi P b - cutChi U b ≤ H1 (cutGrade L U) b := by
  rw [H1, chi_cutGrade hl hu (h1.trans h2)]
  linarith only [cutChi_le_H0_grade hl hu hp h1 h2 b]

lemma H0_cutGrade (b : ℝ) :
    H0 (cutGrade L U) b = betweenH L U b - cutChi L b := by
  apply le_antisymm
  · refine H0_le_cuts (fun P hp ↦ ?_)
    rw [le_sub_iff_add_le, ← cutChi_cutGradeOut hl hu h hp]
    exact hp.cutGradeOut.le_betweenH (le_cutGradeOut hl P) (cutGradeOut_le hl hu h P) b
  · rw [sub_le_iff_le_add]
    exact (hl.has_left h).betweenH_le (fun P hp l u ↦
      sub_le_iff_le_add.mp (cutChi_le_H0_grade hl hu hp l u b))

lemma H1_cutGrade (b : ℝ) :
    H1 (cutGrade L U) b = betweenH L U b - cutChi U b := by
  rw [H1, H0_cutGrade hl hu h, chi_cutGrade hl hu h]
  ring

lemma wins_cutGradeOut (P : Cut (cutGrade L U)) (b : ℝ) :
    Wins L U b (cutGradeOut L U P) ↔ Wins ⊥ ⊤ b P := by
  constructor
  · intro hp
    have hp' := rational_cutGradeOut.mp hp.rational
    refine ⟨hp', bot_le, le_top, ?_⟩
    change _ = H0 _ _
    rw [H0_cutGrade hl hu h, ← hp.value, cutChi_cutGradeOut hl hu h hp']
    ring
  intro hp
  refine ⟨hp.rational.cutGradeOut, le_cutGradeOut hl P, cutGradeOut_le hl hu h P, ?_⟩
  have e : cutChi P b = H0 _ _ := hp.value
  rw [cutChi_cutGradeOut hl hu h hp.rational, e, H0_cutGrade hl hu h, sub_add_cancel]

omit h in
lemma Wins.cutGradeIn {b : ℝ} (hp : Wins L U b P) :
    Wins ⊥ ⊤ b (cutGradeIn L U P) := by
  rwa [← wins_cutGradeOut hl hu hp.hasRational.le, cutGradeOut_in hl hu hp.lower hp.upper]

lemma geCut_cutGrade (s : ℝ) :
    geCut (cutGrade L U) s = cutGradeIn L U (betweenGE L U s) := by
  have hp := (hl.has_left h).winsGE s
  apply le_antisymm _ (hp.cutGradeIn hl hu).le_GE
  rw [← cutGradeOut_le_iff, cutGradeOut_in hl hu hp.lower hp.upper]
  exact ((wins_cutGradeOut hl hu h ..).mpr (wins_geCut ..)).le_GE

lemma gtCut_cutGrade (s : ℝ) :
    gtCut (cutGrade L U) s = cutGradeIn L U (betweenGT L U s) := by
  have hp := (hl.has_left h).winsGT s
  apply le_antisymm (hp.cutGradeIn hl hu).GT_le
  rw [← cutGradeOut_le_iff, cutGradeOut_in hl hu hp.lower hp.upper]
  exact ((wins_cutGradeOut hl hu h ..).mpr (wins_gtCut ..)).GT_le

lemma cutGradeOut_geCut (s : ℝ) :
    cutGradeOut L U (geCut _ s) = betweenGE L U s := by
  have hp := (hl.has_left h).winsGE s
  rw [geCut_cutGrade hl hu h, cutGradeOut_in hl hu hp.lower hp.upper]

lemma cutGradeOut_gtCut (s : ℝ) :
    cutGradeOut L U (gtCut _ s) = betweenGT L U s := by
  have hp := (hl.has_left h).winsGT s
  rw [gtCut_cutGrade hl hu h, cutGradeOut_in hl hu hp.lower hp.upper]

lemma slopesGE_cutGrade_iff (s : ℝ) :
    SlopesGE (cutGrade L U) s ↔ Wins L U (-s) U := by
  rw [SlopesGE, H1_cutGrade hl hu h, sub_eq_zero]
  exact ⟨fun e => ⟨hu,h,le_rfl,e.symm⟩, fun hw => hw.value.symm⟩

lemma slopesLE_cutGrade_iff (s : ℝ) :
    SlopesLE (cutGrade L U) s ↔ Wins L U (-s) L := by
  rw [SlopesLE, H0_cutGrade hl hu h, sub_eq_zero]
  exact ⟨fun e => ⟨hl,le_rfl,h,e.symm⟩, fun hw => hw.value.symm⟩

end

/-! ## Restricting intervals -/

variable {b : ℝ}

lemma betweenH_mono {L' U' : Cut X} (h : HasRational L U)
    (hl : L' ≤ L) (hu : U ≤ U') (b : ℝ) :
    betweenH L U b ≤ betweenH L' U' b :=
  h.betweenH_le (fun _ hp l u => hp.le_betweenH (hl.trans l) (u.trans hu) _)

lemma Wins.restrict (hp : Wins L U b P) {L' U' : Cut X}
    (hl : L ≤ L') (hu : U' ≤ U) (l : L' ≤ P) (u : P ≤ U') :
    Wins L' U' b P :=
  hp.rational.wins_of_ge l u
    ((betweenH_mono ⟨P,hp.rational,l,u⟩ hl hu b).trans_eq hp.value.symm)

lemma Wins.H0_zero (hp : Wins L U b P) (hq : Rational Q)
    (h : P ≤ Q) (hu : Q ≤ U) :
    H0 (cutGrade P Q) b = 0 := by
  rw [H0_cutGrade hp.rational hq h,
    (hp.restrict hp.lower hu le_rfl h).value, sub_self]

lemma Wins.H1_zero (hp : Wins L U b P) (hq : Rational Q)
    (hl : L ≤ Q) (h : Q ≤ P) :
    H1 (cutGrade Q P) b = 0 := by
  rw [H1_cutGrade hq hp.rational h,
    (hp.restrict hl hp.upper h le_rfl).value, sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
