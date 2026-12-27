module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Limits, colimits and abelian structure on paired complexes

The constructions are lane-wise, similarly to Mathlib's
`HomologicalComplexLimits` and `HomologicalComplexAbelian` by J. Riou
for ordinary complexes.
-/

/-
Follows the design in `Mathlib.Algebra.Homology.HomologicalComplexLimits`
and `Mathlib.Algebra.Homology.HomologicalComplexAbelian`. Some short
constructions adapt techniques from these files.
Credit notice for those sources (not authorship of this file);
license copy: `LICENSE` at the repository root.

Copyright (c) 2023 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired.Pair

variable {C D I J : Type*} [Category C] [Category D] [Category J]
  [AddCommGroup I] [One I]

section Preadditive
variable [Preadditive C] [Preadditive D]

/-! ### Explicit limits -/

variable (C I) in
/-- The structure maps as natural transformations in the paired complex. -/
@[simps]
def slot : Blocks (eval C (I := I)) where
  a i := ⟨fun X ↦ X.blocks.a i, fun _ _ f ↦ f.comm.a _⟩
  b i := ⟨fun X ↦ X.blocks.b i, fun _ _ f ↦ f.comm.b _⟩
  c i := ⟨fun X ↦ X.blocks.c i, fun _ _ f ↦ f.comm.c _⟩
  p i := ⟨fun X ↦ X.blocks.p i, fun _ _ f ↦ f.comm.p _⟩

open Functor

section
variable {F : J ⥤ Pair C I}

lemma lift_naturality (s : Cone F)
    (h : ∀ i, IsLimit ((eval C i).mapCone s)) (t : Cone F)
    {i k : I} (α : eval C i ⟶ eval C k) :
    (h i).lift ((eval C i).mapCone t) ≫ α.app s.pt =
      α.app t.pt ≫ (h k).lift ((eval C k).mapCone t) := by
  apply (h k).hom_ext
  intro j
  erw [Category.assoc, Category.assoc, IsLimit.fac]
  erw [← α.naturality (s.π.app j)]
  erw [IsLimit.fac_assoc (h i)]
  exact α.naturality (t.π.app j)

/-- A cone is limiting if it is so on all lanes. -/
def isLimitOfEval (s : Cone F)
    (h : ∀ i, IsLimit ((eval C i).mapCone s)) : IsLimit s where
  lift t := ⟨fun i ↦ (h i).lift ((eval C i).mapCone t), {
    a i := lift_naturality s h t ((slot C I).a i)
    b i := lift_naturality s h t ((slot C I).b i)
    c i := lift_naturality s h t ((slot C I).c i)
    p i := lift_naturality s h t ((slot C I).p i)
  }⟩
  fac _ j := hom_ext fun i ↦ (h i).fac _ j
  uniq t m e := hom_ext fun i ↦ (h i).uniq ((eval C i).mapCone t) (m.f i)
    fun j ↦ (eval C i).congr_map (e j)

variable (s : ∀ i, Cone (F ⋙ eval C i)) (h : ∀ i, IsLimit (s i))

/-- Blocks induced on lane-wise limit. -/
def limBlocks : Blocks (fun i ↦ (s i).pt) where
  a i := (h _).map (s i) (whiskerLeft F ((slot C I).a i))
  b i := (h _).map (s i) (whiskerLeft F ((slot C I).b i))
  c i := (h _).map (s i) (whiskerLeft F ((slot C I).c i))
  p i := (h _).map (s i) (whiskerLeft F ((slot C I).p i))

lemma inter_limBlocks (j : J) :
    Inter (limBlocks s h) (F.obj j).blocks (fun i ↦ (s i).π.app j) := by
  constructor <;> intro i
  all_goals
    symm
    exact IsLimit.map_π ..

/-- Build a cone with given lane-wise limits. -/
@[instance_reducible, simps pt_R pt_blocks π_app_f]
def ofLimit : Cone F where
  pt := {
    R i := (s i).pt
    blocks := limBlocks s h
    isDiff := .of_jointly_mono _ <| by
      intro i _ u hu
      apply (h i).hom_ext
      intro j
      rw [zero_comp]
      exact hu _ _ (F.obj j).isDiff (inter_limBlocks s h j)
  }
  π := {
    app j := ⟨_, inter_limBlocks s h j⟩
    naturality _ _ f := hom_ext fun i ↦ (s i).π.naturality f
  }

def isLimitOfLimit : IsLimit (ofLimit s h) := isLimitOfEval _ h

variable (F) [∀ i, HasLimit (F ⋙ eval C i)]

instance : HasLimit F :=
  .mk ⟨_, isLimitOfLimit _ (fun i ↦ limit.isLimit (F ⋙ eval C i))⟩

instance (k : I) : PreservesLimit F (eval C k) :=
  preservesLimit_of_preserves_limit_cone
    (isLimitOfLimit _ (fun i ↦ limit.isLimit (F ⋙ eval C i))) (limit.isLimit _)
end

instance [HasLimitsOfShape J C] : HasLimitsOfShape J (Pair C I) where

instance [HasLimitsOfShape J C] (i : I) : PreservesLimitsOfShape J (eval C i) where

instance [HasFiniteLimits C] : HasFiniteLimits (Pair C I) :=
  ⟨by intros; infer_instance⟩

instance [HasFiniteLimits C] (i : I) : PreservesFiniteLimits (eval C i) :=
  ⟨by intros; infer_instance⟩

omit [Preadditive D] in
lemma preservesLimit_of_eval (F : J ⥤ D) (G : D ⥤ Pair C I)
    (_ : ∀ i, PreservesLimit F (G ⋙ eval C i)) : PreservesLimit F G :=
  ⟨fun hs ↦ ⟨isLimitOfEval _ (fun i ↦ isLimitOfPreserves (G ⋙ eval C i) hs)⟩⟩

instance [HasLimitsOfShape J C] (G : C ⥤ D) [G.Additive] [PreservesLimitsOfShape J G] :
    PreservesLimitsOfShape J (mapFunctor I G) where
  preservesLimit := preservesLimit_of_eval _ _
    (fun i ↦ inferInstanceAs (PreservesLimit _ (eval C i ⋙ G)))

instance [HasFiniteLimits C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] :
    PreservesFiniteLimits (mapFunctor I G) :=
  ⟨by intros; infer_instance⟩

/-! ### Explicit colimits -/

section
variable {F : J ⥤ Pair C I}

lemma desc_naturality (s : Cocone F)
    (h : ∀ i, IsColimit ((eval C i).mapCocone s)) (t : Cocone F)
    {i k : I} (α : eval C i ⟶ eval C k) :
    (h i).desc ((eval C i).mapCocone t) ≫ α.app t.pt =
      α.app s.pt ≫ (h k).desc ((eval C k).mapCocone t) := by
  apply (h i).hom_ext
  intro j
  erw [IsColimit.fac_assoc, α.naturality_assoc (s.ι.app j)]
  erw [IsColimit.fac (h k)]
  exact α.naturality (t.ι.app j)

/-- A cocone is colimiting if it is so on all lanes. -/
def isColimitOfEval (s : Cocone F)
    (h : ∀ i, IsColimit ((eval C i).mapCocone s)) : IsColimit s where
  desc t := ⟨fun i ↦ (h i).desc ((eval C i).mapCocone t), {
    a i := desc_naturality s h t ((slot C I).a i)
    b i := desc_naturality s h t ((slot C I).b i)
    c i := desc_naturality s h t ((slot C I).c i)
    p i := desc_naturality s h t ((slot C I).p i)
  }⟩
  fac _ j := hom_ext fun i ↦ (h i).fac _ j
  uniq t m e := hom_ext fun i ↦ (h i).uniq ((eval C i).mapCocone t) (m.f i)
    fun j ↦ (eval C i).congr_map (e j)

variable (s : ∀ i, Cocone (F ⋙ eval C i)) (h : ∀ i, IsColimit (s i))

/-- Blocks induced on lane-wise colimit. -/
def colimBlocks : Blocks (fun i ↦ (s i).pt) where
  a i := (h i).map (s _) (whiskerLeft F ((slot C I).a i))
  b i := (h i).map (s _) (whiskerLeft F ((slot C I).b i))
  c i := (h i).map (s _) (whiskerLeft F ((slot C I).c i))
  p i := (h i).map (s _) (whiskerLeft F ((slot C I).p i))

lemma inter_colimBlocks (j : J) :
    Inter (F.obj j).blocks (colimBlocks s h) (fun i ↦ (s i).ι.app j) := by
  constructor <;> intro i <;> exact IsColimit.ι_map ..

/-- Build a cocone with given lane-wise colimits. -/
@[instance_reducible, simps pt_R pt_blocks ι_app_f]
def ofColimit : Cocone F where
  pt := {
    R i := (s i).pt
    blocks := colimBlocks s h
    isDiff := .of_jointly_epi _ <| by
      intro i _ u hu
      apply (h i).hom_ext
      intro j
      rw [comp_zero]
      exact hu _ _ (F.obj j).isDiff (inter_colimBlocks s h j)
  }
  ι := {
    app j := ⟨_, inter_colimBlocks s h j⟩
    naturality _ _ f := hom_ext fun i ↦ (s i).ι.naturality f
  }

def isColimitOfColimit : IsColimit (ofColimit s h) := isColimitOfEval _ h

variable (F) [∀ i, HasColimit (F ⋙ eval C i)]

instance : HasColimit F :=
  .mk ⟨_, isColimitOfColimit _ (fun i ↦ colimit.isColimit (F ⋙ eval C i))⟩

instance (k : I) : PreservesColimit F (eval C k) :=
  preservesColimit_of_preserves_colimit_cocone
    (isColimitOfColimit _ (fun i ↦ colimit.isColimit (F ⋙ eval C i))) (colimit.isColimit _)
end

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Pair C I) where

instance [HasColimitsOfShape J C] (i : I) : PreservesColimitsOfShape J (eval C i) where

instance [HasFiniteColimits C] : HasFiniteColimits (Pair C I) :=
  ⟨by intros; infer_instance⟩

instance [HasFiniteColimits C] (i : I) : PreservesFiniteColimits (eval C i) :=
  ⟨by intros; infer_instance⟩

omit [Preadditive D] in
lemma preservesColimit_of_eval (F : J ⥤ D) (G : D ⥤ Pair C I)
    (_ : ∀ i, PreservesColimit F (G ⋙ eval C i)) : PreservesColimit F G :=
  ⟨fun hs ↦ ⟨isColimitOfEval _ (fun i ↦ isColimitOfPreserves (G ⋙ eval C i) hs)⟩⟩

instance [HasColimitsOfShape J C] (G : C ⥤ D) [G.Additive] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (mapFunctor I G) where
  preservesColimit := preservesColimit_of_eval _ _
    (fun i ↦ inferInstanceAs (PreservesColimit _ (eval C i ⋙ G)))

instance [HasFiniteColimits C] (G : C ⥤ D) [G.Additive] [PreservesFiniteColimits G] :
    PreservesFiniteColimits (mapFunctor I G) :=
  ⟨by intros; infer_instance⟩

/-! ### Zero objects, monomorphisms, epimorphisms -/

variable {X Y : Pair C I} (f : X ⟶ Y)

lemma isZero_iff (X : Pair C I) : IsZero X ↔ ∀ i, IsZero (X.R i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i ↦ (eval C i).congr_map h, fun h ↦ hom_ext h⟩

lemma mono_of_lanes (_ : ∀ i, Mono (f.f i)) : Mono f :=
  ⟨fun _ _ e ↦ hom_ext fun i ↦ (cancel_mono (f.f i)).1 ((eval C i).congr_map e)⟩

instance [HasFiniteLimits C] [Mono f] (i : I) : Mono (f.f i) :=
  inferInstanceAs (Mono ((eval C i).map f))

lemma mono_iff [HasFiniteLimits C] : Mono f ↔ ∀ i, Mono (f.f i) :=
  ⟨fun _ _ ↦ inferInstance, mono_of_lanes f⟩

lemma epi_of_lanes (_ : ∀ i, Epi (f.f i)) : Epi f :=
  ⟨fun _ _ e ↦ hom_ext fun i ↦ (cancel_epi (f.f i)).1 ((eval C i).congr_map e)⟩

instance [HasFiniteColimits C] [Epi f] (i : I) : Epi (f.f i) :=
  inferInstanceAs (Epi ((eval C i).map f))

lemma epi_iff [HasFiniteColimits C] : Epi f ↔ ∀ i, Epi (f.f i) :=
  ⟨fun _ _ ↦ inferInstance, epi_of_lanes f⟩

end Preadditive

/-! ### Abelian structure and lane-wise detection of exactness -/

variable [Abelian C]

instance : IsNormalMonoCategory (Pair C I) where
  normalMonoOfMono f _ := ⟨.mk _ _ (cokernel.condition f)
    (isLimitOfEval _ (Abelian.isLimitMapConeOfKernelForkOfι f <| eval C ·))⟩

instance : IsNormalEpiCategory (Pair C I) where
  normalEpiOfEpi f _ := ⟨.mk _ _ (kernel.condition f)
    (isColimitOfEval _ (Abelian.isColimitMapCoconeOfCokernelCoforkOfπ f <| eval C ·))⟩

instance : Abelian (Pair C I) where

variable (S : ShortComplex (Pair C I))

lemma exact_iff : S.Exact ↔ ∀ i, (S.map (eval C i)).Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology, isZero_iff]
  let e i := S.mapHomologyIso (eval C i)
  exact ⟨fun h i ↦ (h i).of_iso (e i), fun h i ↦ (h i).of_iso (e i).symm⟩

lemma shortExact_iff : S.ShortExact ↔ ∀ i, (S.map (eval C i)).ShortExact := by
  constructor
  · rintro ⟨he⟩ i
    exact ShortComplex.ShortExact.map ⟨he⟩ _
  · intro h
    exact {
      exact := (exact_iff S).2 fun i ↦ (h i).exact
      mono_f := mono_of_lanes _ fun i ↦ (h i).mono_f
      epi_g := epi_of_lanes _ fun i ↦ (h i).epi_g
    }

end BSD.P3.Paired.Pair

end
end OAI.NumberTheory.BirchSwinnertonDyer
