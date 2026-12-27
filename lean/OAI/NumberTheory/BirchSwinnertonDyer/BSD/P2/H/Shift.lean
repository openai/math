module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length

/-!
# Slope calculus: intervals relative to depth shifts
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

variable {A : Arith} {X : A.C}
variable {S T L U : Subobject X}

namespace Depth

variable [Bundle X] (d : Depth A)

lemma subchi_onSub (S : Subobject X) (b : ℝ) :
    subchi (d.onSub S) b = subchi S (b - d.cost) := by
  simp only [subchi, chi, ← subdeg.eq_1, subdeg_onSub, mass_onSub]
  ring

lemma H0_onSub (S : Subobject X) (b : ℝ) :
    H0 (d.onSub S : A.C) b = H0 (S : A.C) (b - d.cost) := by
  apply le_antisymm
  · refine H0_sub_le_of_le fun T hT ↦ ?_
    obtain ⟨U,rfl⟩ := d.exists_onSub_eq (hT.trans (d.onSub_le_down S))
    rw [subchi_onSub]
    exact subchi_le_H0_sub (d.onSub_le_onSub_iff.mp hT) _
  · refine H0_sub_le_of_le fun T hT ↦ ?_
    rw [← subchi_onSub]
    exact subchi_le_H0_sub (d.onSub_mono hT) _

lemma H1_onSub (S : Subobject X) (b : ℝ) :
    H1 (d.onSub S : A.C) b = H1 (S : A.C) (b - d.cost) := by
  rw [H1, H1, H0_onSub]
  exact congrArg _ (d.subchi_onSub S b)


lemma H0_onSub_grade (h : S ≤ T) (b : ℝ) :
    H0 ((d.onSub S).grade (d.onSub T)) b = H0 (S.grade T) (b - d.cost) := by
  apply le_antisymm
  · refine H0_grade_le (d.onSub_mono h) fun R l u ↦ ?_
    obtain ⟨R,rfl⟩ := d.exists_onSub_eq (u.trans (d.onSub_le_down T))
    rw [subchi_onSub, subchi_onSub]
    exact subchi_le_H0_grade (d.onSub_le_onSub_iff.mp l) (d.onSub_le_onSub_iff.mp u) _
  · refine H0_grade_le h fun R l u ↦ ?_
    rw [← subchi_onSub, ← subchi_onSub]
    exact subchi_le_H0_grade (d.onSub_mono l) (d.onSub_mono u) _

lemma H1_onSub_grade (h : S ≤ T) (b : ℝ) :
    H1 ((d.onSub S).grade (d.onSub T)) b = H1 (S.grade T) (b - d.cost) := by
  rw [H1, H1, H0_onSub_grade d h, chi_grade h, chi_grade (d.onSub_mono h), subchi_onSub, subchi_onSub]

variable (X)

lemma H0_down (b : ℝ) :
    H0 (d.down X : A.C) b = H0 X (b - d.cost) := by
  rw [← onSub_top, H0_onSub, H0_iso (asIso (⊤ : Subobject X).arrow)]

lemma H1_down (b : ℝ) :
    H1 (d.down X : A.C) b = H1 X (b - d.cost) := by
  rw [← onSub_top, H1_onSub, H1_iso (asIso (⊤ : Subobject X).arrow)]

end Depth


lemma subchi_mono_of_lift (h : S ≤ T) (g : liftCut T ≤ liftCut S) (b : ℝ) :
    subchi S b ≤ subchi T b := by
  simp only [subchi, chi, ← size_liftCut, g.antisymm (liftCut_mono h)]
  gcongr
  exact subdeg_le h ((liftCut_mono h).antisymm g)

lemma subchi_le_H1_sub (h : S ≤ T) (b : ℝ) :
    subchi S b - subchi T b ≤ H1 (T : A.C) b :=
  sub_le_sub_right (subchi_le_H0_sub h _) _

/-- Negative part comparison via a subquotient incidence. -/
lemma H1_grade_le_grade (h : L ≤ U) (l : S ≤ L) (u : T ≤ U) (st : S ≤ T)
    (gen : liftCut U ≤ liftCut L ⊔ liftCut T) (b : ℝ) :
    H1 (L.grade U) b ≤ H1 (S.grade T) b := by
  apply H1_grade_le h
  intro R hR kR
  have m := subchi_mono_of_lift (sup_le kR u)
    (by rw [liftCut_sup]; exact gen.trans (sup_le_sup_right (liftCut_mono hR) _)) b
  linarith only [m, subchi_modular R T b,
    subchi_le_H1_grade (le_inf (l.trans hR) st) inf_le_right b]


lemma H1_grade_le_sub (h : L ≤ U) (u : T ≤ U)
    (gen : liftCut U ≤ liftCut L ⊔ liftCut T) (b : ℝ) :
    H1 (L.grade U) b ≤ H1 (T : A.C) b := by
  apply H1_grade_le h
  intro R hR kR
  have m := subchi_mono_of_lift (sup_le kR u)
    (by rw [liftCut_sup]; exact gen.trans (sup_le_sup_right (liftCut_mono hR) _)) b
  linarith only [m, subchi_modular R T b, subchi_le_H1_sub (S := R ⊓ T) inf_le_right b]

lemma H1_sub_le_sub (u : T ≤ U) (gen : liftCut U ≤ liftCut T) (b : ℝ) :
    H1 (U : A.C) b ≤ H1 (T : A.C) b := by
  rw [H1,sub_le_iff_le_add]
  apply H0_sub_le_of_le
  intro R kR
  have m := subchi_mono_of_lift (sup_le kR u) (gen.trans (liftCut_mono le_sup_right)) b
  change subchi R b ≤ _ + subchi U b
  linarith only [m, subchi_modular R T b, subchi_le_H1_sub (S := R ⊓ T) inf_le_right b]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
