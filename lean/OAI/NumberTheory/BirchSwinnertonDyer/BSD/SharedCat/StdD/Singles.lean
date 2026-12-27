module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Row
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Efface
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Effacement gives full faithfulness on singles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Category DerivedCategory Pretriangulated

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory C] [HasDerivedCategory D]

omit [HasDerivedCategory C] [HasDerivedCategory D] in
/-- Epic covers of constants admit refinement by an epic map in the base. -/
def RefinesLeft (F : C ⥤ D) : Prop :=
  ∀ {A : C} {X : D} (f : X ⟶ F.obj A) [Epi f],
    ∃ (A' : C) (p : A' ⟶ A), Epi p ∧ ∃ g, F.map p = g ≫ f

omit [HasDerivedCategory C] [HasDerivedCategory D] in
def RefinesRight (F : C ⥤ D) : Prop :=
  ∀ {B : C} {X : D} (f : F.obj B ⟶ X) [Mono f],
    ∃ (B' : C) (p : B ⟶ B'), Mono p ∧ ∃ g, F.map p = f ≫ g

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "S" => singleFunctor C
local notation "T" => singleFunctor D
local notation "G" => F.mapDerivedCategory

def spot (i : ℤ) (A : C) :
    (G).obj ((S i).obj A) ≅ (T i).obj (F.obj A) :=
  (F.mapDerivedCategorySingleFunctor i).app A

variable {A B : C} {i j : ℤ}

@[reassoc]
lemma spot_sq (i : ℤ) (p : A ⟶ B) :
    (G).map ((S i).map p) ≫ (spot F i B).hom =
      (spot F i A).hom ≫ (T i).map (F.map p) :=
  (F.mapDerivedCategorySingleFunctor i).hom.naturality p

def GoodSingles (i j : ℤ) : Prop :=
  ∀ A B, Good G ((S i).obj A) ((S j).obj B)

lemma goodSingles_lt (h : i < j) : GoodSingles F i j := by
  intro A B
  have := TStructure.t.isLE_of_iso (spot F i A).symm i
  have := TStructure.t.isGE_of_iso (spot F j B).symm j
  constructor
  · intro f g _
    rw [TStructure.t.zero f i j h, TStructure.t.zero g i j h]
  · intro f
    exact ⟨0, by rw [(G).map_zero, TStructure.t.zero f i j h]⟩

lemma goodSingles_eq [F.Full] [F.Faithful] (i : ℤ) : GoodSingles F i i := by
  intro A B
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := (S i).map_surjective f
    obtain ⟨g, rfl⟩ := (S i).map_surjective g
    congr 1
    apply F.map_injective
    apply (T i).map_injective
    rw [← cancel_epi (spot F i A).hom, ← spot_sq, ← spot_sq, h]
  · intro f
    obtain ⟨g, h⟩ := (T i).map_surjective
      ((spot F i A).inv ≫ f ≫ (spot F i B).hom)
    obtain ⟨g, rfl⟩ := F.map_surjective g
    refine ⟨(S i).map g, ?_⟩
    rw [← cancel_mono (spot F i B).hom, spot_sq, h, Iso.hom_inv_id_assoc]

variable {F}

lemma efface_more_left (h : i ≠ j)
    (y : (G).obj ((S i).obj A) ⟶ (G).obj ((S j).obj B)) (r : RefinesLeft F) :
    ∃ (A' : C) (p : A' ⟶ A), Epi p ∧ (G).map ((S i).map p) ≫ y = 0 := by
  obtain ⟨_, f, _, t⟩ := efface_left h ((spot F i A).inv ≫ y ≫ (spot F j B).hom)
  obtain ⟨_, p, e, g, b⟩ := r f
  refine ⟨_, p, e, ?_⟩
  rw [← cancel_mono (spot F j B).hom, zero_comp, assoc,
    ← (spot F i A).hom_inv_id_assoc (y ≫ _), spot_sq_assoc, b,
    (T i).map_comp, assoc, t, comp_zero, comp_zero]

lemma efface_more_right (h : i ≠ j)
    (y : (G).obj ((S i).obj A) ⟶ (G).obj ((S j).obj B)) (r : RefinesRight F) :
    ∃ (B' : C) (p : B ⟶ B'), Mono p ∧ y ≫ (G).map ((S j).map p) = 0 := by
  obtain ⟨_, f, _, t⟩ := efface_right h ((spot F i A).inv ≫ y ≫ (spot F j B).hom)
  obtain ⟨B', p, e, g, b⟩ := r f
  refine ⟨_, p, e, ?_⟩
  rw [← cancel_mono (spot F j B').hom, zero_comp, assoc, spot_sq, b,
    (T j).map_comp, ← cancel_epi (spot F i A).inv, comp_zero]
  simpa only [assoc, zero_comp] using congrArg (· ≫ (T j).map g) t

private lemma ses (U : ShortComplex C) (h : U.ShortExact) (i : ℤ) :
    Step ((S i).map U.f) ((S i).map U.g) :=
  step _ (triangleOfSES_distinguished (h.map_of_exact
    (HomologicalComplex.single C (.up ℤ) i)))

private lemma for_epi (p : A ⟶ B) [Epi p] (i : ℤ) :
    Step ((S i).map (kernel.ι p)) ((S i).map p) :=
  ses (ShortComplex.mk _ _ (kernel.condition p))
    (@ShortComplex.ShortExact.mk _ _ _ _
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      (inferInstanceAs (Mono (kernel.ι p))) (inferInstanceAs (Epi p))) i

private lemma for_mono (p : A ⟶ B) [Mono p] (j : ℤ) :
    Step ((S j).map p) ((S j).map (cokernel.π p)) :=
  ses (ShortComplex.mk _ _ (cokernel.condition p))
    (@ShortComplex.ShortExact.mk _ _ _ _
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel p))
      (inferInstanceAs (Mono p)) (inferInstanceAs (Epi (cokernel.π p)))) j

private def shifted (m n k : ℤ) (h : k + n = m) (A : C) :
    ((S m).obj A)⟦k⟧ ≅ (S n).obj A :=
  ((singleFunctors C).shiftIso k n m h).app A

lemma GoodSingles.left (r : RefinesLeft F) (h : i ≠ j) (ih : GoodSingles F (i-1) j) :
    GoodSingles F i j := by
  intro A B
  have a (U : C) : Good G (((S i).obj U)⟦(1 : ℤ)⟧) ((S j).obj B) :=
    good_iso _ (shifted i (i-1) 1 (by omega) U) (.refl _) (ih _ _)
  rw [good_iff]
  constructor
  · intro y z
    obtain ⟨_, p, _, e⟩ := efface_left h y
    obtain ⟨δ, d⟩ := for_epi p i
    have q := rot_of_distTriang _ d
    exact inj_left (step _ q) (step _ (rot_of_distTriang _ q)) (a _) (a _) y e z
  · intro y
    obtain ⟨_, p, _, e⟩ := efface_more_left h y r
    obtain ⟨δ, d⟩ := for_epi p i
    exact surj_left (step _ (rot_of_distTriang _ d)) (a _) y e

lemma GoodSingles.right (r : RefinesRight F) (h : i ≠ j) (ih : GoodSingles F i (j+1)) :
    GoodSingles F i j := by
  intro A B
  have a (U : C) : Good G ((S i).obj A) (((S j).obj U)⟦(-1 : ℤ)⟧) :=
    good_iso _ (.refl _) (shifted j (j+1) (-1) (by omega) U) (ih _ _)
  rw [good_iff]
  constructor
  · intro y z
    obtain ⟨_, p, _, e⟩ := efface_right h y
    obtain ⟨δ, d⟩ := for_mono p j
    have q := inv_rot_of_distTriang _ d
    exact inj_right (step _ (inv_rot_of_distTriang _ q)) (step _ q) (a _) (a _) y e z
  · intro y
    obtain ⟨_, p, _, e⟩ := efface_more_right h y r
    obtain ⟨δ, d⟩ := for_mono p j
    exact surj_right (step _ (inv_rot_of_distTriang _ d)) (a _) y e

lemma goodSingles [F.Full] [F.Faithful] (r : RefinesLeft F ∨ RefinesRight F)
    (i j : ℤ) : GoodSingles F i j := by
  suffices ∀ n : ℕ, i-j ≤ n → GoodSingles F i j from this (i-j).toNat (by omega)
  intro n
  induction n generalizing i j with
  | zero =>
    intro h
    rcases (show i ≤ j by omega).lt_or_eq with t|rfl
    · exact goodSingles_lt F t
    exact goodSingles_eq F i
  | succ n ih =>
    intro h
    by_cases e : i = j
    · subst j; exact goodSingles_eq F i
    rcases r with r|r
    · exact GoodSingles.left r e (ih _ _ (by omega))
    · exact GoodSingles.right r e (ih _ _ (by omega))

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
