module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Comparison maps on subquotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  (F : C ⥤ D) {X Y : C}

def toFmap (S : Subobject X) : F.obj (S : C) ⟶ (fmap F S : D) :=
  factorThruImageSubobject (F.map S.arrow)

instance (S : Subobject X) : Epi (toFmap F S) :=
  inferInstanceAs (Epi (factorThruImageSubobject (F.map S.arrow)))

@[reassoc (attr := simp)]
lemma toFmap_arrow (S : Subobject X) : toFmap F S ≫ (fmap F S).arrow = F.map S.arrow :=
  imageSubobject_arrow_comp _

lemma isIso_toFmap (S : Subobject X) [Mono (F.map S.arrow)] :
    IsIso (toFmap F S) := by
  have : Mono (toFmap F S) := mono_of_mono_fac (toFmap_arrow F S)
  exact isIso_of_mono_of_epi _

instance [F.PreservesMonomorphisms] (S : Subobject X) : IsIso (toFmap F S) :=
  isIso_toFmap F S

variable [Abelian C]

lemma push_fmap_le_of_le {S : Subobject X} {T : Subobject Y}
    {f : X ⟶ Y} (h : S.push f ≤ T) : (fmap F S).push (F.map f) ≤ fmap F T :=
  (push_fmap_le ..).trans (fmap_mono F h)

@[reassoc]
lemma toFmap_naturality {S : Subobject X} {T : Subobject Y}
    (f : X ⟶ Y) (h : S.push f ≤ T) :
    F.map (subRestrict f h) ≫ toFmap F T =
      toFmap F S ≫ subRestrict (F.map f) (push_fmap_le_of_le F h) := by
  rw [← cancel_mono (fmap F T).arrow, Category.assoc, toFmap_arrow, Category.assoc,
    subRestrict_arrow, toFmap_arrow_assoc, ← F.map_comp, subRestrict_arrow, F.map_comp]

section
variable [F.PreservesZeroMorphisms]

def fromQuotFmap (S : Subobject X) : (fmap F S).quot ⟶ F.obj S.quot :=
  cokernel.desc _ (F.map S.proj) (by
    rw [← cancel_epi (toFmap F S), toFmap_arrow_assoc, ← F.map_comp,
      cokernel.condition, F.map_zero, comp_zero])

@[reassoc (attr := simp)]
lemma proj_fromQuotFmap (S : Subobject X) :
    (fmap F S).proj ≫ fromQuotFmap F S = F.map S.proj :=
  cokernel.π_desc ..

instance [F.PreservesEpimorphisms] (S : Subobject X) :
    Epi (fromQuotFmap F S) :=
  epi_of_epi_fac (proj_fromQuotFmap F S)

lemma mono_fromQuotFmap_iff (S : Subobject X) :
    Mono (fromQuotFmap F S) ↔ fmap F S = kernelSubobject (F.map S.proj) := by
  rw [← kernel_eq_bot_iff, ← (pull_injective (fmap F S).proj).eq_iff,
    pull_proj_bot, ← kernel_comp, proj_fromQuotFmap, eq_comm]

instance [PreservesFiniteLimits F] (S : Subobject X) : Mono (fromQuotFmap F S) := by
  rw [mono_fromQuotFmap_iff, ← fmap_kernel, kernel_proj]

instance [PreservesFiniteColimits F] (S : Subobject X) : IsIso (fromQuotFmap F S) := by
  rw [isIso_iff_mono_and_epi, mono_fromQuotFmap_iff]
  have e : (S.subSC.map F).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (CokernelCofork.mapIsColimit _ (cokernelIsCokernel S.arrow) F)
  exact ⟨(ShortComplex.exact_iff_image_eq_kernel _).mp e, inferInstance⟩

@[reassoc]
lemma fromQuotFmap_naturality {S : Subobject X} {T : Subobject Y}
    (f : X ⟶ Y) (h : S.push f ≤ T) :
    quotMap (F.map f) (push_fmap_le_of_le F h) ≫ fromQuotFmap F T =
      fromQuotFmap F S ≫ F.map (quotMap f h) := by
  rw [← cancel_epi (fmap F S).proj, proj_quotMap_assoc, proj_fromQuotFmap,
    proj_fromQuotFmap_assoc, ← F.map_comp S.proj, proj_quotMap, F.map_comp]

end

section
variable [PreservesFiniteColimits F]

def toFmapGrade (S T : Subobject X) :
    F.obj (grade S T) ⟶ grade (fmap F S) (fmap F T) := by
  let f := F.map (gradeι S T) ≫ inv (fromQuotFmap F S)
  let U := (fmap F T).push (fmap F S).proj
  exact U.factorThru f (image_le_iff.mp (by
    unfold f U
    rw [image_comp, ← fmap_image, image_gradeι, fmap_push, ← push_comp,
      ← proj_fromQuotFmap, Category.assoc, IsIso.hom_inv_id, Category.comp_id]))

@[reassoc]
lemma toFmapGrade_gradeι (S T : Subobject X) :
    toFmapGrade F S T ≫ gradeι _ _ ≫ fromQuotFmap F S = F.map (gradeι S T) := by
  have e : toFmapGrade F S T ≫ gradeι _ _ =
      F.map (gradeι S T) ≫ inv (fromQuotFmap F S) := by
    unfold toFmapGrade gradeι
    exact factorThru_arrow ..
  rw [← Category.assoc, e, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

@[reassoc]
lemma gradeπ_toFmapGrade (S T : Subobject X) :
    F.map (gradeπ S T) ≫ toFmapGrade F S T =
      toFmap F T ≫ gradeπ (fmap F S) (fmap F T) := by
  rw [← cancel_mono (gradeι (fmap F S) (fmap F T) ≫ fromQuotFmap F S), Category.assoc,
    toFmapGrade_gradeι, ← F.map_comp, gradeπ_gradeι, Category.assoc,
    gradeπ_gradeι_assoc, proj_fromQuotFmap, toFmap_arrow_assoc, F.map_comp]

instance (S T : Subobject X) : Epi (toFmapGrade F S T) :=
  epi_of_epi_fac (gradeπ_toFmapGrade F S T)

instance [F.PreservesMonomorphisms] (S T : Subobject X) : IsIso (toFmapGrade F S T) := by
  have := mono_of_mono_fac (toFmapGrade_gradeι F S T)
  exact isIso_of_mono_of_epi _

@[reassoc]
lemma toFmapGrade_naturality {S T : Subobject X} {S' T' : Subobject Y}
    (f : X ⟶ Y) (h : S.push f ≤ S') (k : T.push f ≤ T') :
    F.map (gradeMap f h k) ≫ toFmapGrade F S' T' =
      toFmapGrade F S T ≫ gradeMap (F.map f) (push_fmap_le_of_le F h) (push_fmap_le_of_le F k) := by
  rw [← cancel_epi (F.map (gradeπ S T)), ← Category.assoc, ← F.map_comp, gradeπ_gradeMap,
    F.map_comp, Category.assoc, gradeπ_toFmapGrade, toFmap_naturality_assoc,
    gradeπ_toFmapGrade_assoc, gradeπ_gradeMap]

end

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
