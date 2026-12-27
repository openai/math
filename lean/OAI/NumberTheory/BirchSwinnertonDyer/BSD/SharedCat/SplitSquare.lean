module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv

/-!
# Pullbacks with a split epimorphic leg

The splitting entails "reassembly" operations and absoluteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits Preadditive

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {P X Y Z : C}

/-- Split coordinates on a pullback square. -/
structure SplitSquare (f : P ⟶ X) (g : P ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z) where
  w : f ≫ p = g ≫ q
  s : Z ⟶ X
  s_p : s ≫ p = 𝟙 _
  a : X ⟶ P
  b : Y ⟶ P
  a_f : a ≫ f = 𝟙 _ - p ≫ s
  a_g : a ≫ g = 0
  b_f : b ≫ f = q ≫ s
  b_g : b ≫ g = 𝟙 _
  total : f ≫ a + g ≫ b = 𝟙 _

variable {f : P ⟶ X} {g : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}

namespace SplitSquare

attribute [reassoc (attr := simp)] s_p a_f a_g b_f b_g

variable (S : SplitSquare f g p q)

lemma reassemble {T : C} (k : T ⟶ P) :
    (k ≫ f) ≫ S.a + (k ≫ g) ≫ S.b = k := by
  rw [Category.assoc, Category.assoc, ← comp_add, S.total, Category.comp_id]

include S

lemma isPullback : IsPullback f g p q := by
  refine .mk' S.w ?_ ?_
  · intro T k l h i
    rw [← S.reassemble k,h,i,S.reassemble]
  · intro T u v h
    refine ⟨u ≫ S.a + v ≫ S.b, ?_, by simp⟩
    rw [add_comp,Category.assoc,S.a_f,comp_sub,Category.comp_id,Category.assoc,S.b_f,
      ← Category.assoc,h,Category.assoc,sub_add_cancel]

lemma split_p : IsSplitEpi p := .mk' ⟨S.s,S.s_p⟩

lemma split_g : IsSplitEpi g := .mk' ⟨S.b,S.b_g⟩

omit S

def ofSection (sq : IsPullback f g p q) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 _) :
    SplitSquare f g p q where
  w := sq.w
  s := s
  s_p := hs
  a := sq.lift (𝟙 _ - p ≫ s) 0 (by simp [hs])
  b := sq.lift (q ≫ s) (𝟙 _) (by simp [hs])
  a_f := sq.lift_fst ..
  a_g := sq.lift_snd ..
  b_f := sq.lift_fst ..
  b_g := sq.lift_snd ..
  total := sq.hom_ext (by simp [sq.w_assoc]) (by simp)

def ofIsPullback (sq : IsPullback f g p q) [IsSplitEpi p] : SplitSquare f g p q :=
  ofSection sq (section_ p) (by simp)

@[simps]
def map (F : C ⥤ D) [F.Additive] :
    SplitSquare (F.map f) (F.map g) (F.map p) (F.map q) where
  w := by rw [← F.map_comp,S.w,F.map_comp]
  s := F.map S.s
  s_p := by rw [← F.map_comp,S.s_p,F.map_id]
  a := F.map S.a
  b := F.map S.b
  a_f := by rw [← F.map_comp,S.a_f,F.map_sub,F.map_comp,F.map_id]
  a_g := by rw [← F.map_comp,S.a_g,F.map_zero]
  b_f := by rw [← F.map_comp,S.b_f,F.map_comp]
  b_g := by rw [← F.map_comp,S.b_g,F.map_id]
  total := by rw [← F.map_comp,← F.map_comp,← F.map_add,S.total,F.map_id]

end SplitSquare

lemma isPullback_map_of_split (sq : IsPullback f g p q) [IsSplitEpi p]
    (F : C ⥤ D) [F.Additive] : IsPullback (F.map f) (F.map g) (F.map p) (F.map q) :=
  ((SplitSquare.ofIsPullback sq).map F).isPullback

lemma hasPullback_of_split [IsIdempotentComplete C] [HasBinaryBiproduct X Y]
    (p : X ⟶ Z) (q : Y ⟶ Z) [IsSplitEpi p] : HasPullback p q := by
  let d : X ⊞ Y ⟶ Z := biprod.fst ≫ p - biprod.snd ≫ q
  have : IsSplitEpi d := .mk' ⟨section_ p ≫ biprod.inl, by simp [d]⟩
  have := (HasGInv.of_isSplitEpi d).hasKernel
  suffices IsPullback (kernel.ι d ≫ biprod.fst) (kernel.ι d ≫ biprod.snd) p q from this.hasPullback
  refine .mk' ?_ ?_ ?_
  · rw [Category.assoc,Category.assoc, ← sub_eq_zero, ← comp_sub]
    exact kernel.condition d
  · intro T k l h i
    rw [← cancel_mono (kernel.ι d)]
    exact biprod.hom_ext _ _ (by simpa) (by simpa)
  · intro T u v h
    exact ⟨kernel.lift d (biprod.lift u v) (by simp [d,h]), by simp, by simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
