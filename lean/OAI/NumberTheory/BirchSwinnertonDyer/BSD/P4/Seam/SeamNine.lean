module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract.RetractMore
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# Nine lemma with exact squares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Seam

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
variable {W' X' Y' Z' : C} {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'}
variable {a : W ⟶ W'} {b : X ⟶ X'} {c : Y ⟶ Y'} {d : Z ⟶ Z'}

private lemma fst (mf : f ≫ b = a ≫ f') (mg : g ≫ c = a ≫ g') :
    biprod.lift f g ≫ biprod.map b c = a ≫ biprod.lift f' g' := by
  ext <;> simp [mf, mg]

private lemma snd (mi : i ≫ d = b ≫ i') (mj : j ≫ d = c ≫ j') :
    biprod.desc i j ≫ d = biprod.map b c ≫ biprod.desc i' j' := by
  ext <;> simp [mi, mj]

private def fstRetract (X Y : C) : Retract X (X ⊞ Y) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩

private lemma fstRetract_comm (b : X ⟶ X') (c : Y ⟶ Y') :
    (fstRetract X Y).Comm (fstRetract X' Y') b (biprod.map b c) :=
  ⟨by simp [fstRetract], by simp [fstRetract]⟩

variable {W'' X'' Y'' Z'' : C} {f'' : W'' ⟶ X''} {g'' : W'' ⟶ Y''}
  {i'' : X'' ⟶ Z''} {j'' : Y'' ⟶ Z''}
variable {a' : W' ⟶ W''} {b' : X' ⟶ X''} {c' : Y' ⟶ Y''} {d' : Z' ⟶ Z''}

lemma nine (h : Seam f g i j) (h' : Seam f' g' i' j') (h'' : Seam f'' g'' i'' j'')
    (ha : IsSES a a') (hd : IsSES d d')
    (hi : Mono i'') (hj : Mono j'')
    (mf : f ≫ b = a ≫ f') (mg : g ≫ c = a ≫ g')
    (mi : i ≫ d = b ≫ i') (mj : j ≫ d = c ≫ j')
    (mf' : f' ≫ b' = a' ≫ f'') (mg' : g' ≫ c' = a' ≫ g'')
    (mi' : i' ≫ d' = b' ≫ i'') (mj' : j' ≫ d' = c' ≫ j'') :
    IsSES b b' := by
  refine (fstRetract_comm b c).isSES (fstRetract_comm b' c') ?_

  refine h.ses.nine_mid h'.ses h''.ses ha hd ?_ (fst mf mg) (snd mi mj) (fst mf' mg') (snd mi' mj')
  have z : b ≫ b' = 0 := by
    rw [← cancel_mono i'', assoc, ← mi', ← assoc, ← mi, assoc, hd.zero, comp_zero, zero_comp]
  have z' : c ≫ c' = 0 := by
    rw [← cancel_mono j'', assoc, ← mj', ← assoc, ← mj, assoc, hd.zero, comp_zero, zero_comp]
  ext <;> simp [z, z']

end BSD.P4.Seam

end OAI.NumberTheory.BirchSwinnertonDyer
