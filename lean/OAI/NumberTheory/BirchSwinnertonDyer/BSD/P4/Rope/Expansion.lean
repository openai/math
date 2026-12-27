module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Prediction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Completion.API

/-!
# Formal expansions and projection naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open CategoryTheory Limits P3.Stars SharedCat

variable {P : Config} {C : Type*} [Category* C]

lemma domain (P : Config) : Domain base (short P) :=
  .short _ (mul_pos (by norm_num) P.pos)

namespace Expansion
variable [Preadditive C] {X Y : Sys P C} {l : X.Laws} {m : Y.Laws}
variable (F : Expansion l) (G : Expansion m)

lemma epic_of_epic [HasLimitsOfShape ℕᵒᵖ C]
    [(lim (J := ℕᵒᵖ) (C := C)).PreservesEpimorphisms]
    (e : X.Epic) : F.Epic := fun a =>
  F.eval_epi (domain P) e a rfl

lemma epic_of_split (e : X.Split) : F.Epic := by
  intro a
  have := F.eval_split (domain P) e a rfl
  infer_instance

variable [HasLimitsOfSize.{0,0} C]

def chosen (l : X.Laws) : Expansion l :=
  FaceLimit.chosen (domain P) l.toLaws.subdivision


end Expansion

open P3.Paired
variable [Abelian C] [HasLimitsOfSize.{0,0} C]
variable {X Y : Sys P C} {l : X.Laws} {m : Y.Laws}
variable {F : Expansion l} {G : Expansion m} {s : Script P}

namespace Script.Prediction

variable {A B : Pair C ℤ} {L : Lines X A.R} {M : Lines Y B.R}
variable {S : Sums A.R} {T : Sums B.R}

@[reassoc]
lemma naturality (h : s.Prediction F A L S) (k : s.Prediction G B M T)
    {f : X ⟶ Y} (g : A ⟶ B) (e : L.Inter M f g.f) :
    h.projection ≫ Pair.complexMap' S T g =
      (cube ℕ).cochainMap (F.morph G f.slice) ≫ k.projection := by
  ext n
  simp only [HomologicalComplex.comp_f, projection_f, Pair.complexMap'_f, project,
    Expansion.select, row, Expansion.probe, Category.assoc,
    (cube ℕ).cochainMap_π_assoc]
  simp_rw [Preadditive.sum_comp, Category.assoc, e.read,
    Preadditive.comp_sum, F.morph_eval_assoc (f := f.slice)]
  rfl


/-- Degree one of the projection reads just the singleton at vertex 0. -/
lemma projection_f_one (h : s.Prediction F A L S) (sound : s.Sound X) :
    h.projection.f 1 =
      F.select 1 ≫ F.probe 0 1 first ≫ L.give 1 first ≫ (S 1).inr := by
  have : IsEmpty (Center (1-1)) := Center.isEmpty _ (by decide)
  rw [projection_f,project,row,Fintype.sum_unique]
  change F.select 1 ≫ F.probe 1 1 first ≫ s.read L S 1 first = _
  rw [read,Finset.univ_eq_empty,Finset.sum_empty,Fintype.sum_unique,
      BinSum.lift_right]
  change F.select 1 ≫ F.probe 1 1 first ≫
    (X.run (s.readNew 1) first first ≫ L.give 1 first) ≫ (S 1).inr = _
  rw [sound.initial,Category.assoc,Expansion.probe,F.eval_arr_assoc]
  rfl

end Script.Prediction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
