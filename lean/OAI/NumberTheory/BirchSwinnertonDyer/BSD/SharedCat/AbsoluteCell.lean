module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
public import Mathlib.Algebra.Category.Grp.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal

/-!
# Absolute exactness of cellular complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type*} [Category* D] [Preadditive D]

section iso

variable {K L : CochainComplex C ℤ} {n : ℤ}

lemma AbsoluteExactAt.onIso (h : AbsoluteExactAt K n) (e : K ≅ L) : AbsoluteExactAt L n :=
  h.of_equiv (.ofIso e.symm)

lemma Amplitude.onIso {s : Set ℤ} (h : Amplitude K s) (e : K ≅ L) : Amplitude L s :=
  h.of_equiv (.ofIso e.symm)

end iso

namespace Cell

variable {I : Type*} [Preorder I] (c : Cell I)
  (F : C ⥤ D) [F.Additive]


section

variable [c.HasCochain C] {X Y : I ⥤ C} {n : ℤ}

section

variable [c.HasCochain D]
  [∀ n, PreservesLimitsOfShape (Discrete {i // c.deg i = n}) F]

lemma absoluteExactAt_map (h : AbsoluteExactAt (c.cochain X) n) :
    AbsoluteExactAt (c.cochain (X ⋙ F)) n :=
  (h.map F).onIso (c.cochainIso F X)

lemma amplitude_cochain_map {s} (h : Amplitude (c.cochain X) s) :
    Amplitude (c.cochain (X ⋙ F)) s :=
  (h.map F).onIso (c.cochainIso F X)

lemma weakNullAt_cochainMap_map {f : X ⟶ Y} (h : WeakNullAt (c.cochainMap f) n) :
    WeakNullAt (c.cochainMap (Functor.whiskerRight f F)) n := by
  have h := ((h.map F).post (c.cochainComparison F Y)).pre (inv (c.cochainComparison F X))
  rwa [cochainComparison_naturality, IsIso.inv_hom_id_assoc] at h

end


variable [∀ n, Finite {i // c.deg i = n}]

lemma weakNullAt_cochainMap_iff_test (f : X ⟶ Y) (n : ℤ) :
    WeakNullAt (c.cochainMap f) n ↔
      ∀ (G : C ⥤ AddCommGrpCat.{v}) [G.Additive],
        homologyMap (c.cochainMap (Functor.whiskerRight f G)) n = 0 := by
  constructor
  · exact fun h G _ => (c.weakNullAt_cochainMap_map G h).homologyMap_eq_zero
  intro h
  refine (weakNullAt_iff_test ..).mpr fun G _ => ?_
  rw [← cancel_mono (homologyMap (c.cochainComparison G Y) n), zero_comp,
    ← homologyMap_comp, cochainComparison_naturality, homologyMap_comp, h, comp_zero]

lemma absoluteExactAt_iff_test (X : I ⥤ C) (n : ℤ) :
    AbsoluteExactAt (c.cochain X) n ↔
      ∀ (G : C ⥤ AddCommGrpCat.{v}) [G.Additive], (c.cochain (X ⋙ G)).ExactAt n := by
  refine ⟨fun h G _ => (c.absoluteExactAt_map G h).exactAt, fun h => ?_⟩
  refine (SharedCat.absoluteExactAt_iff_test ..).mpr fun G _ => ?_
  exact (exactAt_iff_isZero_homology ..).mpr
    ((h G).isZero_homology.of_iso (asIso (homologyMap (c.cochainComparison G X) n)))

end


section

variable [HasLimitsOfShape (Discrete I) C] {X Y : ChDiagram I C} {n : ℤ}

section

variable [HasLimitsOfShape (Discrete I) D]
  [PreservesLimitsOfShape (Discrete I) F]

lemma absoluteExactAt_total_map (h : AbsoluteExactAt (c.total X) n) :
    AbsoluteExactAt (c.total (X ⋙ F.mapHomologicalComplex _)) n :=
  (h.map F).onIso (c.totalIso F X)

lemma amplitude_total_map {s} (h : Amplitude (c.total X) s) :
    Amplitude (c.total (X ⋙ F.mapHomologicalComplex _)) s :=
  (h.map F).onIso (c.totalIso F X)

lemma weakNullAt_totalMap_map {f : X ⟶ Y} (h : WeakNullAt (c.totalMap f) n) :
    WeakNullAt (c.totalMap (Functor.whiskerRight f (F.mapHomologicalComplex _))) n := by
  have h := ((h.map F).post (c.totalComparison F Y)).pre (inv (c.totalComparison F X))
  rwa [totalComparison_naturality, IsIso.inv_hom_id_assoc] at h

end


variable [Finite I]

lemma weakNullAt_totalMap_iff_test (f : X ⟶ Y) (n : ℤ) :
    WeakNullAt (c.totalMap f) n ↔
      ∀ (G : C ⥤ AddCommGrpCat.{v}) [G.Additive],
        homologyMap (c.totalMap (Functor.whiskerRight f (G.mapHomologicalComplex _))) n = 0 := by
  constructor
  · exact fun h G _ => (c.weakNullAt_totalMap_map G h).homologyMap_eq_zero
  intro h
  refine (weakNullAt_iff_test ..).mpr fun G _ => ?_
  rw [← cancel_mono (homologyMap (c.totalComparison G Y) n), zero_comp,
    ← homologyMap_comp, totalComparison_naturality, homologyMap_comp, h, comp_zero]

lemma absoluteExactAt_total_iff_test (X : ChDiagram I C) (n : ℤ) :
    AbsoluteExactAt (c.total X) n ↔
      ∀ (G : C ⥤ AddCommGrpCat.{v}) [G.Additive], (c.total (X ⋙ G.mapHomologicalComplex _)).ExactAt n := by
  refine ⟨fun h G _ => (c.absoluteExactAt_total_map G h).exactAt, fun h => ?_⟩
  refine (SharedCat.absoluteExactAt_iff_test ..).mpr fun G _ => ?_
  exact (exactAt_iff_isZero_homology ..).mpr
    ((h G).isZero_homology.of_iso (asIso (homologyMap (c.totalComparison G X) n)))

end

end Cell

section ends

variable (K : CochainComplex C ℤ)

lemma absoluteExactAt_low (n) [K.IsStrictlyGE n] :
    AbsoluteExactAt K n ↔ IsSplitMono (K.d n (n+1)) := by
  have h := K.isZero_of_isStrictlyGE n (n-1)
  rw [AbsoluteExactAt, h.eq_of_src (K.d _ n) 0, AbsExact.left_zero_iff]

lemma absoluteExactAt_high (n) [K.IsStrictlyLE n] :
    AbsoluteExactAt K n ↔ IsSplitEpi (K.d (n-1) n) := by
  have h := K.isZero_of_isStrictlyLE n (n+1)
  rw [AbsoluteExactAt, h.eq_of_tgt (K.d n _) 0, AbsExact.right_zero_iff]

omit [Preadditive C]

lemma splitMono_square {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') [IsIso a] [IsIso b] (h : f ≫ b = a ≫ g) :
    IsSplitMono f ↔ IsSplitMono g := by
  constructor
  · intro _
    rw [show g = inv a ≫ f ≫ b by rw [h, IsIso.inv_hom_id_assoc]]
    infer_instance
  · intro _
    rw [show f = (a ≫ g) ≫ inv b by rw [← h, Category.assoc]; simp]
    infer_instance

lemma splitEpi_square {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') [IsIso a] [IsIso b] (h : f ≫ b = a ≫ g) :
    IsSplitEpi f ↔ IsSplitEpi g := by
  constructor
  · intro _
    rw [show g = inv a ≫ f ≫ b by rw [h, IsIso.inv_hom_id_assoc]]
    infer_instance
  · intro _
    rw [show f = (a ≫ g) ≫ inv b by rw [← h, Category.assoc]; simp]
    infer_instance

end ends

variable {I : Type*} [LinearOrder I]

namespace Cube

variable [Subsingleton I] [(cube I).HasCochain C] (X : Finset I ⥤ C) (i : I)

lemma absoluteExactAt_zero :
    AbsoluteExactAt ((cube I).cochain X) 0 ↔
      IsSplitMono (X.map (homOfLE (Finset.empty_subset {i}))) := by
  have := solo_empty.isIso_π X
  have := (solo_singleton i).isIso_π X
  have := isStrictlyGE X
  have h := splitMono_square _ _ (d_π_singleton X i)
  exact (absoluteExactAt_low _ 0).trans h

lemma absoluteExactAt_one :
    AbsoluteExactAt ((cube I).cochain X) 1 ↔
      IsSplitEpi (X.map (homOfLE (Finset.empty_subset {i}))) := by
  have := solo_empty.isIso_π X
  have := (solo_singleton i).isIso_π X
  have := isStrictlyLE_one X
  have h := splitEpi_square _ _ (d_π_singleton X i)
  exact (absoluteExactAt_high _ 1).trans h

end Cube

namespace CubeFr

variable (i : I) [(cubeFr {i}).HasCochain C] (X : Subsets {i} ⥤ C)

private lemma solo_one : (cubeFr {i}).Solo 1 ⟨{i}, le_rfl⟩ := by
  simpa using solo_self {i}

private lemma isStrictlyLE_one : ((cubeFr {i}).cochain X).IsStrictlyLE 1 := by
  simpa using isStrictlyLE {i} X

lemma absoluteExactAt_zero :
    AbsoluteExactAt ((cubeFr {i}).cochain X) 0 ↔
      IsSplitMono (X.map (homOfLE (show (⟨∅, Finset.empty_subset _⟩ : Subsets {i}) ≤
        ⟨{i}, le_rfl⟩ from Finset.empty_subset _))) := by
  have := (solo_empty {i}).isIso_π X
  have := (solo_one i).isIso_π X
  have := isStrictlyGE _ X
  have h := splitMono_square _ _ (d_π_singleton {i} X i (by simp))
  exact (absoluteExactAt_low _ 0).trans h

lemma absoluteExactAt_one :
    AbsoluteExactAt ((cubeFr {i}).cochain X) 1 ↔
      IsSplitEpi (X.map (homOfLE (show (⟨∅, Finset.empty_subset _⟩ : Subsets {i}) ≤
        ⟨{i}, le_rfl⟩ from Finset.empty_subset _))) := by
  have := (solo_empty {i}).isIso_π X
  have := (solo_one i).isIso_π X
  have := isStrictlyLE_one _ X
  have h := splitEpi_square _ _ (d_π_singleton {i} X i (by simp))
  exact (absoluteExactAt_high _ 1).trans h

end CubeFr
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
